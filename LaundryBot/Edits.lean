import Lean.Data.Json
import LaundryBot.Table

/-! Перевод правок с языка Claude на язык `Table.check`, а разрешённых — на язык Google. -/

namespace LaundryBot.Edits

open Lean (Json JsonNumber toJson)
open Table (Cell Edit Sheet Value)

def rat (n : JsonNumber) : Rat := mkRat n.mantissa (10 ^ n.exponent)

def sheets : List Sheet := [.journal, .prices, .questions]

/-- `Журнал!C57` -/
def cell (text : String) : Except String Cell := do
  let bad := s!"«{text}»: нужен адрес одной ячейки, например Журнал!C57. Листы: Журнал, Цены, Вопросы"
  let [name, address] := (text.replace "'" "").splitOn "!" | throw bad
  let some sheet := sheets.find? (·.name = name) | throw bad
  match address.toList with
  | letter :: digits =>
    unless 'A' ≤ letter ∧ letter ≤ 'Z' ∧ digits ≠ [] ∧ digits.length ≤ 5 ∧ digits.all Char.isDigit do
      throw bad
    return ⟨sheet, Nat.ofDigitChars 10 digits 0, letter.toNat - 65⟩
  | [] => throw bad

/-- День как число: так его хранят Google Таблицы. -/
def day (d m y : Nat) : Option Nat :=
  let leap := y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0)
  let days := if m = 2 then (if leap then 29 else 28) else if m ∈ [4, 6, 9, 11] then 30 else 31
  if 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ days ∧ 2000 ≤ y ∧ y < 2100 then
    let (y, m) := if m ≤ 2 then (y - 1, m + 9) else (y, m - 3)
    some (365 * y + y / 4 - y / 100 + y / 400 + (153 * m + 2) / 5 + d - 693900)
  else none

example : day 1 12 2026 = some 46357 ∧ day 25 12 2026 = some 46381 ∧ day 1 3 2028 = some 46813 ∧
    day 29 2 2027 = none := by decide

def date (text : String) : Option Nat := do
  let [d, m, y] := (text.splitOn ".").map (·.toNat?) | none
  day (← d) (← m) (← y)

inductive Kind where
  | date | number | text

def kind (c : Cell) : Kind :=
  match c.sheet, c.col with
  | .journal, 0 | .prices, 1 | .questions, 7 => .date
  | .journal, 2 | .journal, 3 | .journal, 4 | .journal, 6 => .number
  | .prices, 2 | .prices, 3 | .prices, 4 | .questions, 0 => .number
  | _, _ => .text

/-- Число, которое уйдёт в таблицу: не больше четырёх знаков после точки. -/
def rounded (q : Rat) : Value := .number (Calc.units q / 10000)

def edit (address : String) (value : Json) : Except String Edit := do
  let c ← cell address
  let bad (what : String) : Except String Edit := throw s!"{address}: {what}"
  let given := match value with
    | .str s => s.trimAscii.toString
    | _ => ""
  match value, kind c with
  | .null, _ => return { cell := c, value := .empty }
  | .num n, .text => return { cell := c, value := .text (toString n) }
  | .num n, _ => return { cell := c, value := rounded (rat n) }
  | .str _, kind =>
    if given = "" then return { cell := c, value := .empty }
    match kind with
    | .text => return { cell := c, value := .text given }
    | .date =>
      let some day := date given | bad "нужна дата, например 05.12.2026"
      return { cell := c, value := .number (day : Nat) }
    | .number =>
      if c.sheet = .journal ∧ given = "?" then return { cell := c, value := .text "?" }
      let sum := if given.startsWith "=" then (given.drop 1).toString else given
      let some q := Calc.value sum | bad "нужно число, «?» или пример вроде =10*200+12*100"
      -- точка в формуле русской таблицы сломалась бы, поэтому дробные примеры пишем уже посчитанными
      if given.startsWith "=" ∧ ¬ sum.contains '.' then
        return { cell := c, value := .number q, formula := some given }
      return { cell := c, value := rounded q }
  | _, _ => bad "нужно число или текст"

def parse (args : Json) : Except String (List Edit × Option Int) := do
  let cells ← (← args.getObjVal? "cells").getArr?
  if cells.isEmpty then throw "cells: нет ни одной правки"
  if cells.size > 1000 then throw "cells: не больше 1000 правок за раз"
  let edits ← cells.toList.mapM fun item => do
    edit (← item.getObjValAs? String "cell") ((item.getObjVal? "value").toOption.getD .null)
  match args.getObjVal? "question" with
  | .error _ | .ok .null => return (edits, none)
  | .ok question => return (edits, some (← question.getInt?))

/-! ## Для Google -/

/-- Что лежит в ячейке, по `effectiveValue`. -/
def value (cell : Json) : Value :=
  match cell.getObjVal? "effectiveValue" with
  | .error _ => .empty
  | .ok effective =>
    match effective.getObjVal? "numberValue", effective.getObjVal? "stringValue",
        effective.getObjVal? "boolValue" with
    | .ok (.num n), _, _ => .number (rat n)
    | _, .ok (.str ""), _ => .empty
    | _, .ok (.str s), _ => .text s
    | _, _, .ok (.bool b) => .text (toString b)
    | _, _, _ => .text "#ошибка"

/-- Статус вопроса считает формула. Для нового вопроса бот её добавляет. -/
def status (row : Nat) : String :=
  s!"=IF(C{row}=\"\";\"\";IF(E{row}=\"да\";\"Закрыт\";IF(D{row}=\"\";\"Ждёт ответа\";\"Есть ответ\")))"

def request (sheetId : Int) (row col : Nat) (cell : Json) : Json :=
  .mkObj [("updateCells", .mkObj [("fields", "userEnteredValue"), ("rows", .arr #[.mkObj [("values", .arr #[cell])]]),
    ("start", .mkObj [("sheetId", toJson sheetId), ("rowIndex", toJson (row - 1)), ("columnIndex", toJson col)])])]

def entered (e : Edit) : Json :=
  let put (key : String) (value : Json) : Json := .mkObj [("userEnteredValue", .mkObj [(key, value)])]
  match e.formula, e.value with
  | some formula, _ => put "formulaValue" formula
  | none, .empty => .mkObj []
  | none, .text s => put "stringValue" s
  | none, .number q => put "numberValue" (.num ⟨Calc.units q, 4⟩)

def requests (sheetId : Sheet → Int) (edits : List Edit) : List Json :=
  edits.flatMap fun e =>
    request (sheetId e.cell.sheet) e.cell.row e.cell.col (entered e) ::
      if e.cell.sheet = .questions ∧ e.cell.col = 0 then
        [request (sheetId .questions) e.cell.row 5
          (.mkObj [("userEnteredValue", .mkObj [("formulaValue", status e.cell.row)])])]
      else []

end LaundryBot.Edits
