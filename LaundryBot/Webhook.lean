import LaundryBot.Update

/-! Кому отвечает вебхук. Адрес открыт всему интернету, поэтому решает секрет в заголовке. -/

namespace LaundryBot.Webhook

open Lean (Json)

def path : String := "/webhook"

inductive Gate where
  | notFound | unauthorized | pass
  deriving DecidableEq

/-- Telegram присылает секрет в заголовке. Без него дальше не пускаем. -/
def gate (secret target : String) (header : Option String) : Gate :=
  if target ≠ path then .notFound
  else if header = some secret then .pass
  else .unauthorized

/-- Что запрос поручает боту. Тело чужих запросов даже не разбирается. -/
def order (secret target : String) (header : Option String) (body : String) : Update :=
  match gate secret target header with
  | .pass => match Json.parse body with
    | .ok update => .parse update
    | .error _ => .ignored
  | _ => .ignored

/-- **Без секрета боту ничего не поручить,** что бы ни было в запросе. -/
theorem no_secret_no_order (secret target : String) (header : Option String) (body : String)
    (h : header ≠ some secret) : order secret target header body = .ignored := by
  unfold order gate
  split
  · rename_i hp
    split at hp <;> simp_all
  · rfl

theorem pass_iff (secret target : String) (header : Option String) :
    gate secret target header = .pass ↔ target = path ∧ header = some secret := by
  unfold gate
  split <;> try split
  all_goals simp_all

end LaundryBot.Webhook
