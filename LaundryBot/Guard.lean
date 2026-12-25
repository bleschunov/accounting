import LaundryBot.Session

/-!
Хук Claude Code: разрешает только читать и только одну таблицу, ту, что в SPREADSHEET_ID.

Вход в Google открывает все таблицы аккаунта, а сессия идёт без присмотра.
-/

namespace LaundryBot.Guard

open Lean (Json)

/-- Таблица, которую просит вызов. -/
def asked (call : Json) : Except String String := do
  (← (← call.getObjVal? "tool_input").getObjVal? "spreadsheetId").getStr?

/-- Какой инструмент вызывают. -/
def tool (call : Json) : Option String := (call.getObjValAs? String "tool_name").toOption

def reads (call : Json) : Bool :=
  match tool call with
  | some name => Session.readers.contains name
  | none => false

def check (allowed : Option String) (input : String) : Except String Unit := do
  let some allowed := allowed | throw "Не задана SPREADSHEET_ID"
  if allowed = "" then throw "Не задана SPREADSHEET_ID"
  let call ← Json.parse input
  if !reads call then throw "Google Таблицы доступны только для чтения, записывай инструментом write"
  if (← asked call) = allowed then pure ()
  else throw s!"Можно работать только с таблицей {allowed}"

/-- Claude Code читает 0 как «можно», 2 — как «нельзя». -/
def exitCode : Except String Unit → UInt8
  | .ok _ => 0
  | .error _ => 2

/--
**Чужая таблица недоступна, а наша открыта только для чтения.** Вызов проходит, только если он
читает и только таблицу из настроек.
-/
theorem only_reads_our_table (allowed : Option String) (input : String)
    (h : exitCode (check allowed input) = 0) :
    ∃ id call name, allowed = some id ∧ id ≠ "" ∧ Json.parse input = .ok call ∧ asked call = .ok id ∧
      tool call = some name ∧ name ∈ Session.readers := by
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
      · rename_i hid
        cases hp : Json.parse input with
        | error e => simp [hp] at hc
        | ok call =>
          simp only [hp] at hc
          split at hc
          · cases hc
          · rename_i hr
            cases ha : asked call with
            | error e => simp [ha] at hc
            | ok t =>
              simp only [ha] at hc
              split at hc
              · rename_i ht
                unfold reads at hr
                cases hn : tool call with
                | none => simp [hn] at hr
                | some name =>
                  exact ⟨id, call, name, rfl, hid, rfl, by rw [ha, ht], hn, by simpa [hn] using hr⟩
              · cases hc

/-- И наоборот: читать свою таблицу хук не мешает. -/
theorem our_table_passes (id input : String) (call : Json) (hid : id ≠ "")
    (hp : Json.parse input = .ok call) (hr : reads call = true) (ha : asked call = .ok id) :
    exitCode (check (some id) input) = 0 := by
  simp [check, hid, hp, hr, ha, bind, Except.bind, pure, Except.pure, exitCode]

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
