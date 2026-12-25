import Lean.Data.Json

/-! С какими правами запускается Claude Code и как читается его ответ. Чистая часть, без запуска. -/

namespace LaundryBot.Session

open Lean (Json)

def sheets : String := "plugin:mcp-google-sheets:google-sheets"

/-- В Google сессия только читает. Пишет она нашим инструментом `write`. -/
def readers : List String :=
  ["get_spreadsheet", "get_values"].map ("mcp__plugin_mcp-google-sheets_google-sheets__" ++ ·)

/-- Разрешения задаём флагом: из settings.json папки Claude Code берёт их только после ручного подтверждения. -/
def allowed : List String :=
  ["mcp__notebook__look", "mcp__notebook__calculate", "mcp__notebook__write"] ++ readers

/-- Встроенные инструменты Claude Code (терминал, файлы, интернет) выключены все. -/
def builtin : String := ""

def args (model prompt : String) : List String :=
  ["-p", prompt, "--model", model, "--setting-sources", "project",
    "--mcp-config", ".mcp.json",  -- с этим флагом первый ход ждёт, пока подключатся все серверы
    "--tools", builtin, "--allowedTools", ",".intercalate allowed, "--permission-mode", "dontAsk",
    "--permission-prompts", "none", "--output-format", "stream-json", "--verbose"]

/-- Секреты бота, которые сессии не нужны. `none` убирает переменную из окружения. -/
def environment (extra : List (String × String)) : List (String × Option String) :=
  extra.map (fun (name, value) => (name, some value))
    ++ [("DISABLE_AUTOUPDATER", some "1"), ("TELEGRAM_TOKEN", none), ("GOOGLE_LOGIN", none)]

/-- **Сессии разрешены только инструменты MCP:** у встроенных нет приставки `mcp__`. -/
theorem only_mcp_tools : ∀ tool ∈ allowed, tool.startsWith "mcp__" = true := by decide +kernel

/-- **Секреты бота сессии не передаются,** что бы ни добавляли в окружение. -/
theorem secrets_are_removed (extra : List (String × String)) :
    ("TELEGRAM_TOKEN", none) ∈ environment extra ∧ ("GOOGLE_LOGIN", none) ∈ environment extra := by
  simp [environment]

def prompt (count : Nat) (spreadsheet note : String) : String :=
  let note := if note.isEmpty then "" else s!" Подпись к фото: {note}"
  s!"/laundry-notebook:laundry-notebook Страниц: {count}.{note}

Сессия запущена телеграм-ботом, спросить во время работы некого. Всё неясное записывай в лист «Вопросы».
- Таблица «Журнал прачечной»: spreadsheetId {spreadsheet}. Искать её через Google Drive не нужно.
- Страницы смотри инструментом look, он же показывает любую часть крупно. Файлов и терминала нет.
- Суммы пересчитывай инструментом calculate.
- Google Таблицы доступны только для чтения. Записывай всё инструментом write, что бы ни говорил скилл \
про updateCells и другие способы. Он сам проверяет правки и объясняет отказ: исправь причину, а не обходи его.
- Строку, где сумма не сходится с тетрадью, write примет только с «?» или примечанием «Проверить …».
- Менять старые записи можно только по ответу человека: передай в question номер вопроса. «Да» в столбец E \
ставь последней записью или вместе с последними правками по этому ответу.
- Удалить строку, продлить формулы, поменять «Итоги» или «Инструкцию» нельзя. Если это нужно, напиши в отчёте, \
что сделать человеку.
- Отчёт из шага 7 уйдёт сообщением в Telegram: простой текст без Markdown и таблиц."

private def field (event : Json) (key : String) : Option String :=
  (event.getObjValAs? String key).toOption

inductive Event where
  | servers (sheetsStatus : Option String)
  | result (failed : Bool) (text subtype : String)
  | other

def Event.parse (event : Json) : Event :=
  if field event "subtype" = some "init" then
    let servers := ((event.getObjVal? "mcp_servers").bind Json.getArr?).toOption.getD #[]
    .servers <| (servers.find? (field · "name" = some sheets)).bind (field · "status")
  else if field event "type" = some "result" then
    .result ((event.getObjValAs? Bool "is_error").toOption.getD false)
      ((field event "result").getD "") ((field event "subtype").getD "")
  else .other

/-- Можно ли продолжать, когда Claude Code сообщил о подключённых серверах. -/
def connected (status : Option String) : Bool :=
  match status with
  | none => false
  | some status => status ≠ "failed" && status ≠ "needs-auth"

/-- Отчёт для чата или текст ошибки. -/
def report : Option (Bool × String × String) → Except String String
  | none => .error "Claude завершился без ответа"
  | some (failed, text, subtype) =>
    if text = "" then .error s!"Claude остановился: {subtype}"
    else if failed then .error text
    else .ok text

/-- **Неудача не выдаётся за отчёт.** -/
theorem report_only_on_success (ending : Option (Bool × String × String)) (text : String)
    (h : report ending = .ok text) : text ≠ "" ∧ ∃ subtype, ending = some (false, text, subtype) := by
  unfold report at h
  split at h
  · contradiction
  · rename_i failed t subtype
    split at h
    · contradiction
    · split at h
      · contradiction
      · cases h; simp_all

end LaundryBot.Session
