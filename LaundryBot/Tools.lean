import LaundryBot.Calc
import LaundryBot.Crop
import LaundryBot.Google

/-!
MCP-сервер с тремя узкими инструментами: посмотреть кусок страницы крупно, посчитать и записать в таблицу.

Благодаря ему сессии Claude не нужны ни терминал, ни доступ к файлам.
-/

namespace LaundryBot.Tools

open Lean (Json toJson)
open System (FilePath)

def text (value : String) : Json := .mkObj [("type", "text"), ("text", value)]

def pages : IO (Array FilePath) := do
  let files ← FilePath.readDir (← env "PAGES_DIR")
  let files := files.filter fun file => file.fileName.startsWith "page-" && file.fileName.endsWith ".jpg"
  return (files.map (·.path.toString)).qsort (· < ·) |>.map FilePath.mk

def look (args : Json) : IO (List Json) := do
  let bound (name : String) (default : Rat) : IO Rat :=
    match args.getObjVal? name with
    | .ok (.num value) => pure (Edits.rat value)
    | .ok .null | .error _ => pure default
    | .ok _ => throw <| IO.userError s!"{name} должно быть числом"
  let files ← pages
  let .ok page := args.getObjValAs? Nat "page" | throw <| IO.userError "page — номер страницы с 1"
  let some file := if page = 0 then none else files[page - 1]?
    | throw <| IO.userError s!"Страницы {page} нет, всего страниц: {files.size}"
  let (left, right, top, bottom) := (← bound "left" 0, ← bound "right" 100, ← bound "top" 0, ← bound "bottom" 100)
  unless 0 ≤ left ∧ left < right ∧ right ≤ 100 ∧ 0 ≤ top ∧ top < bottom ∧ bottom ≤ 100 do
    throw <| IO.userError "Границы от 0 до 100: left меньше right, top меньше bottom"
  let side (name : String) : IO Nat := do
    let some size := (← sh "vipsheader" #["-f", name, file.toString]).trimAscii.toString.toNat?
      | throw <| IO.userError "страница не открылась"
    return size
  let (x0, x1) := Crop.span (← side "width") left right
  let (y0, y1) := Crop.span (← side "height") top bottom
  let (width, height) := (x1 - x0, y1 - y0)
  let longest := max width height
  let size (x : Nat) := toString (Crop.scale longest x)
  IO.FS.withTempDir fun dir => do
    let (part, out) := ((dir / "part.v").toString, dir / "part.jpg")
    discard <| sh "vips" #["crop", file.toString, part, toString x0, toString y0, toString width, toString height]
    discard <| sh "vips" #["thumbnail", part, s!"{out}[Q=88]", size width, "--height", size height, "--size", "force"]
    return [.mkObj [("type", "image"), ("mimeType", "image/jpeg"),
      ("data", Base64.encode (← IO.FS.readBinFile out))]]

def calculate (args : Json) : IO (List Json) := do
  let .ok examples := args.getObjValAs? (Array String) "expressions"
    | throw <| IO.userError "expressions — список примеров строками"
  return examples.toList.map fun example_ => text s!"{example_} = {Calc.answer example_}"

def write (args : Json) : IO (List Json) := return [text (← Google.write args)]

def bounds : List (String × Json) :=
  [("left", 0), ("top", 0), ("right", 100), ("bottom", 100)].map fun (name, default) =>
    (name, .mkObj [("type", "number"), ("default", toJson (default : Nat))])

def tools : List (String × String × List (String × Json) × String × (Json → IO (List Json))) :=
  [("look", "Показывает страницу тетради или её часть крупно.

page — номер страницы с 1. Границы в процентах от ширины и высоты: left=0, top=20, right=100, bottom=45
покажет полосу от 20% до 45% высоты. Чем меньше кусок, тем он крупнее.",
      ("page", .mkObj [("type", "integer")]) :: bounds, "page", look),
    ("calculate", "Считает примеры, например [\"95*40 + 298*50\", \"(1200-300)/45\"]. Можно +, -, *, / и скобки.",
      [("expressions", .mkObj [("type", "array"), ("items", .mkObj [("type", "string")])])],
      "expressions", calculate),
    ("write", "Записывает правки в «Журнал прачечной»: все сразу или ни одной. Перед записью сам читает таблицу.

cells — правки вида {\"cell\": \"Журнал!C57\", \"value\": 54}. Листы: Журнал (столбцы A–E, G, I), Цены (A–H), \
Вопросы (A–E, G, H). Даты строкой 05.12.2026, доплаты можно примером =10*200+12*100, «?» — если не читается. \
Пустая строка снимает пометку. Формулы и статус вопроса бот ведёт сам.
question — номер вопроса, на который ответил человек. Без него менять уже внесённое нельзя.

Не примет: стирание записей; строку «Журнала», где сумма не сходится со столбцом G, а пометки «?» или \
«Проверить …» нет; ответ за человека. Новых клиентов пиши в «Цены» тем же вызовом, что и заказ, или раньше.",
      [("cells", .mkObj [("type", "array"), ("items", .mkObj [("type", "object"),
          ("properties", .mkObj [("cell", .mkObj [("type", "string")]),
            ("value", .mkObj [("type", .arr #["string", "number"])])]),
          ("required", .arr #["cell", "value"])])]),
        ("question", .mkObj [("type", "integer")])], "cells", write)]

def call (params : Json) : IO Json := do
  let name := (params.getObjValAs? String "name").toOption.getD ""
  let args := (params.getObjVal? "arguments").toOption.getD (.mkObj [])
  try
    let some (_, _, _, _, run) := tools.find? (·.1 = name)
      | throw <| IO.userError s!"Инструмента {name} нет"
    return .mkObj [("content", .arr (← run args).toArray), ("isError", false)]
  catch error => return .mkObj [("content", .arr #[text (toString error)]), ("isError", true)]

def respond (method : String) (params : Json) : IO (Except (Int × String) Json) := do
  match method with
  | "initialize" =>
    let version := (params.getObjValAs? String "protocolVersion").toOption.getD "2025-06-18"
    return .ok <| .mkObj [("protocolVersion", version), ("capabilities", .mkObj [("tools", .mkObj [])]),
      ("serverInfo", .mkObj [("name", "notebook"), ("version", "1.0.0")])]
  | "ping" => return .ok (.mkObj [])
  | "tools/list" =>
    return .ok <| .mkObj [("tools", .arr <| Array.map (fun (name, about, fields, required, _) =>
      .mkObj [("name", name), ("description", about),
        ("inputSchema", .mkObj [("type", "object"), ("properties", .mkObj fields),
          ("required", .arr #[toJson required])])]) tools.toArray)]
  | "tools/call" => return .ok (← call params)
  | _ => return .error (-32601, s!"Метода {method} нет")

partial def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then return
  match Json.parse line with
  | .error _ => IO.eprintln "tools: строка не разобралась"
  | .ok request =>
    -- без id приходят уведомления, на них не отвечают
    if let (.ok id, .ok method) := (request.getObjVal? "id", request.getObjValAs? String "method") then
      let answer ← respond method ((request.getObjVal? "params").toOption.getD (.mkObj []))
      let body := match answer with
        | .ok result => ("result", result)
        | .error (code, message) => ("error", .mkObj [("code", toJson code), ("message", message)])
      let out ← IO.getStdout
      out.putStrLn (Json.mkObj [("jsonrpc", "2.0"), ("id", id), body]).compress
      out.flush
  main

end LaundryBot.Tools
