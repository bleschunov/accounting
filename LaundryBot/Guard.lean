import Lean.Data.Json

/-!
Хук Claude Code: разрешает работать только с одной таблицей, той, что в SPREADSHEET_ID.

Вход в Google открывает все таблицы аккаунта, а сессия идёт без присмотра.
-/

namespace LaundryBot.Guard

open Lean (Json)

/-- Таблица, которую просит вызов. -/
def asked (call : Json) : Except String String := do
  (← (← call.getObjVal? "tool_input").getObjVal? "spreadsheetId").getStr?

def check (allowed : Option String) (input : String) : Except String Unit := do
  let some allowed := allowed | throw "Не задана SPREADSHEET_ID"
  if allowed = "" then throw "Не задана SPREADSHEET_ID"
  if (← asked (← Json.parse input)) = allowed then pure ()
  else throw s!"Можно работать только с таблицей {allowed}"

/-- Claude Code читает 0 как «можно», 2 — как «нельзя». -/
def exitCode : Except String Unit → UInt8
  | .ok _ => 0
  | .error _ => 2

/-- **Чужая таблица недоступна.** Вызов проходит, только если он про таблицу из настроек. -/
theorem only_our_table (allowed : Option String) (input : String)
    (h : exitCode (check allowed input) = 0) :
    ∃ id call, allowed = some id ∧ id ≠ "" ∧ Json.parse input = .ok call ∧ asked call = .ok id := by
  cases hc : check allowed input with
  | error e => simp [hc, exitCode] at h
  | ok u =>
    unfold check at hc
    cases allowed with
    | none => cases hc
    | some id =>
      simp only [bind, Except.bind, pure, Except.pure] at hc
      split at hc
      · cases hc
      · cases hp : Json.parse input with
        | error e => simp [hp] at hc
        | ok call =>
          cases ha : asked call with
          | error e => simp [hp, ha] at hc
          | ok t =>
            simp only [hp, ha] at hc
            split at hc
            · rename_i hid ht; exact ⟨id, call, rfl, hid, rfl, by rw [ha, ht]⟩
            · cases hc

/-- И наоборот: свою таблицу хук не блокирует. -/
theorem our_table_passes (id input : String) (call : Json) (hid : id ≠ "")
    (hp : Json.parse input = .ok call) (ha : asked call = .ok id) :
    exitCode (check (some id) input) = 0 := by
  simp [check, hid, hp, ha, bind, Except.bind, pure, Except.pure, exitCode]

def main : IO UInt8 := do
  let verdict ← try
      return exitCode (← run)
    catch error => pure error
  IO.eprintln s!"Проверка таблицы не сработала: {verdict}"
  return 2
where
  run : IO (Except String Unit) := do
    let verdict := check (← IO.getEnv "SPREADSHEET_ID") (← (← IO.getStdin).readToEnd)
    if let .error reason := verdict then IO.eprintln reason
    return verdict

end LaundryBot.Guard
