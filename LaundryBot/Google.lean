import Std.Data.HashMap
import LaundryBot.Edits
import LaundryBot.Shell

/-! Вход в Google и запись в таблицу через тот же MCP-сервер Google, которым читает сессия. -/

namespace LaundryBot.Google

open Lean (Json)
open System (FilePath)
open Table (Cell Edit Sheet Value)

def loginFile : IO FilePath := return FilePath.mk (← env "HOME") / ".config/google-mcp/login.json"

/-- Меняет сохранённый вход на токен, который действует час. Ошибку можно показать в чате. -/
def token : IO (Except String String) := do
  let broken := "Файл входа в Google испорчен"
  let .ok login := Json.parse (← IO.FS.readFile (← loginFile)) | return .error broken
  let .ok fields := login.getObj? | return .error broken
  let fields := fields.toList.filterMap fun (key, value) => value.getStr?.toOption.map (key, ·)
  let url := (← IO.getEnv "GOOGLE_TOKEN_URL").getD "https://oauth2.googleapis.com/token"
  let answer ← try
      curl url (fields.filter (·.1 ≠ "grant_type") ++ [("grant_type", "refresh_token")]) [("max-time", "20")]
    catch error =>
      log "ERROR" s!"Google: {error}"
      return .error "Google не отвечает"
  match (Json.parse answer).bind (·.getObjValAs? String "access_token") with
  | .ok token => return .ok token
  | .error _ =>
    let reason := (Json.parse answer).bind (·.getObjValAs? String "error")
    log "ERROR" s!"Google отказал: {reason.toOption}"
    return .error "Google не принял вход, нужно войти заново и запустить scripts/setup.sh"

/-- Ответ MCP приходит или просто JSON, или потоком событий: строками «data: …». -/
def message (answer : String) : Except String Json :=
  match Json.parse answer with
  | .ok json => .ok json
  | .error _ =>
    let events := (answer.splitOn "\n").filterMap fun line =>
      if line.startsWith "data:" then (Json.parse (line.drop 5).toString).toOption else none
    match events.reverse.find? fun event => (event.getObjVal? "id").isOk with
    | some json => .ok json
    | none => .error "Google Таблицы ответили непонятно"

def call (token tool : String) (args : List (String × Json)) : IO Json := do
  let url := (← IO.getEnv "GOOGLE_SHEETS_URL").getD "https://sheetsmcp.googleapis.com/mcp/v1"
  let args := ("spreadsheetId", Json.str (← env "SPREADSHEET_ID")) :: args
  let body := Json.mkObj [("jsonrpc", "2.0"), ("id", (1 : Nat)), ("method", "tools/call"),
    ("params", .mkObj [("name", tool), ("arguments", .mkObj args)])]
  let answer ← curl url [] [("header", s!"authorization: Bearer {token}"),
    ("header", "content-type: application/json"), ("header", "accept: application/json, text/event-stream"),
    ("data-raw", body.compress)]
  let answer ← IO.ofExcept (message answer)
  let .ok result := answer.getObjVal? "result"
    | throw <| IO.userError s!"Google Таблицы: {((answer.getObjVal? "error").toOption.map (·.compress)).getD "нет ответа"}"
  let text := (((result.getObjVal? "content").bind (·.getArrVal? 0)).bind (·.getObjValAs? String "text")).toOption
  if (result.getObjValAs? Bool "isError").toOption = some true then
    throw <| IO.userError s!"Google Таблицы: {text.getD "ошибка без объяснения"}"
  let payload ← match result.getObjVal? "structuredContent" with
    | .ok payload => pure payload
    | .error _ => IO.ofExcept (Json.parse (text.getD ""))
  return match payload.getObjVal? "content" with
    | .ok (.obj content) => .obj content
    | _ => payload

structure Snapshot where
  table : Table.Table
  sheetId : Sheet → Int

/-- Читает всё, что нужно для проверки правок. -/
def snapshot (token : String) : IO Snapshot := do
  let answer ← call token "get_spreadsheet" [
    ("ranges", .arr #["Журнал!A2:E", "Журнал!G2:G", "Журнал!I2:I", "Цены!A4:H200", "Вопросы!A6:H1000"]),
    ("fields", .arr #["sheets.properties.sheetId", "sheets.properties.title", "sheets.data.startRow",
      "sheets.data.startColumn", "sheets.data.rowData.values.effectiveValue"])]
  let mut cells : Std.HashMap Cell Value := {}
  let mut ids : List (Sheet × Int) := []
  let mut blocks := 0
  for sheet in ← IO.ofExcept ((answer.getObjVal? "sheets").bind (·.getArr?)) do
    let title := ((sheet.getObjVal? "properties").bind (·.getObjValAs? String "title")).toOption
    let some kind := Edits.sheets.find? (some ·.name = title) | continue
    ids := (kind, ← IO.ofExcept ((sheet.getObjVal? "properties").bind (·.getObjValAs? Int "sheetId"))) :: ids
    for block in ← IO.ofExcept ((sheet.getObjVal? "data").bind (·.getArr?)) do
      blocks := blocks + 1
      let top := (block.getObjValAs? Nat "startRow").toOption.getD 0
      let left := (block.getObjValAs? Nat "startColumn").toOption.getD 0
      let rows := ((block.getObjVal? "rowData").bind (·.getArr?)).toOption.getD #[]
      for row in rows, i in [0:rows.size] do
        let values := ((row.getObjVal? "values").bind (·.getArr?)).toOption.getD #[]
        for cell in values, j in [0:values.size] do
          if Edits.value cell ≠ .empty then
            cells := cells.insert ⟨kind, top + i + 1, left + j⟩ (Edits.value cell)
  -- если таблица прочиталась не вся, проверка решила бы, что ячейки пустые
  unless ids.length = 3 ∧ blocks = 5 do
    throw <| IO.userError "Таблица прочиталась не целиком: нужны листы «Журнал», «Цены» и «Вопросы»"
  let found := cells
  let known := ids
  return { table := fun c => found.getD c .empty, sheetId := fun s => (known.lookup s).getD 0 }

/-- Проверяет правки по свежей таблице и записывает: все или ни одной. -/
def write (args : Json) : IO String := do
  let (edits, question) ← IO.ofExcept (Edits.parse args)
  let token ← IO.ofExcept (← token)
  let now ← try snapshot token catch _ => snapshot token
  match Table.check now.table question edits with
  | .error reason => throw <| IO.userError s!"Ничего не записано. {reason}"
  | .ok () =>
    try discard <| call token "update_spreadsheet" [("requests", .arr (Edits.requests now.sheetId edits).toArray)]
    catch error =>
      throw <| IO.userError s!"{error}\nНеизвестно, записалось ли. Прочитай эти ячейки и только потом повторяй."
    return s!"Записано ячеек: {edits.length}"

end LaundryBot.Google
