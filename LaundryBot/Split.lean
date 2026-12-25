/-! Режет длинный отчёт на сообщения под лимит Telegram, по возможности на границе строк. -/

namespace LaundryBot.Split

/-- Telegram считает длину в единицах UTF-16: эмодзи и редкие знаки занимают две. -/
def width (c : Char) : Nat := if c.val < 0x10000 then 1 else 2

def size (text : List Char) : Nat := (text.map width).sum

/-- Самое длинное начало, которое влезает в лимит, и остаток. -/
def fit : Nat → List Char → List Char × List Char
  | _, [] => ([], [])
  | limit, c :: rest =>
    if width c ≤ limit then
      let (now, later) := fit (limit - width c) rest
      (c :: now, later)
    else ([], c :: rest)

/-- Делит после последнего перевода строки. Если его нет, всё остаётся в первой части. -/
def lastLine : List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest =>
    match lastLine rest with
    | some (a, b) => some (c :: a, b)
    | none => if c = '\n' then some ([c], rest) else none

/-- Первое сообщение и всё, что после него. -/
def next (limit : Nat) (text : List Char) : List Char × List Char :=
  let (now, later) := fit limit text
  if later = [] then (now, []) else
    match lastLine now with
    | some (a, b) => (a, b ++ later)
    | none => (now, later)

theorem width_le (c : Char) : 1 ≤ width c ∧ width c ≤ 2 := by
  unfold width; split <;> omega

theorem fit_append (limit : Nat) (text : List Char) :
    (fit limit text).1 ++ (fit limit text).2 = text := by
  induction text generalizing limit with
  | nil => rfl
  | cons c rest ih => simp only [fit]; split <;> simp [ih]

theorem fit_size (limit : Nat) (text : List Char) : size (fit limit text).1 ≤ limit := by
  induction text generalizing limit with
  | nil => simp [fit, size]
  | cons c rest ih =>
    simp only [fit]
    split
    · have := ih (limit - width c)
      simp only [size, List.map_cons, List.sum_cons] at this ⊢
      omega
    · simp [size]

theorem fit_ne_nil {limit : Nat} (h : 2 ≤ limit) {text : List Char} (ht : text ≠ []) :
    (fit limit text).1 ≠ [] := by
  cases text with
  | nil => exact absurd rfl ht
  | cons c rest =>
    have := width_le c
    simp only [fit]
    split
    · simp
    · omega

theorem lastLine_append {text a b : List Char} (h : lastLine text = some (a, b)) :
    a ++ b = text ∧ a ≠ [] := by
  induction text generalizing a b with
  | nil => simp [lastLine] at h
  | cons c rest ih =>
    simp only [lastLine] at h
    split at h
    · rename_i x y hxy
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [(ih hxy).1]
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp
      · simp at h

theorem size_append (a b : List Char) : size (a ++ b) = size a + size b := by
  simp [size]

theorem next_append (limit : Nat) (text : List Char) :
    (next limit text).1 ++ (next limit text).2 = text := by
  have whole := fit_append limit text
  simp only [next]
  split
  · rename_i h; simpa [h] using whole
  · split
    · rename_i h; rw [← List.append_assoc, (lastLine_append h).1, whole]
    · exact whole

theorem next_size (limit : Nat) (text : List Char) : size (next limit text).1 ≤ limit := by
  have small := fit_size limit text
  simp only [next]
  split
  · exact small
  · split
    · rename_i h
      rw [← (lastLine_append h).1, size_append] at small
      dsimp only
      omega
    · exact small

theorem next_ne_nil {limit : Nat} (h : 2 ≤ limit) {text : List Char} (ht : text ≠ []) :
    (next limit text).1 ≠ [] := by
  have some := fit_ne_nil h ht
  simp only [next]
  split
  · exact some
  · split
    · rename_i h; exact (lastLine_append h).2
    · exact some

theorem next_shorter {limit : Nat} (h : 2 ≤ limit) {text : List Char} (ht : text ≠ []) :
    (next limit text).2.length < text.length := by
  have := congrArg List.length (next_append limit text)
  have := List.length_pos_iff.mpr (next_ne_nil h ht)
  simp only [List.length_append] at *
  omega

def split (limit : Nat) (h : 2 ≤ limit) (text : List Char) : List (List Char) :=
  if _ht : text = [] then []
  else (next limit text).1 :: split limit h (next limit text).2
termination_by text.length
decreasing_by exact next_shorter h _ht

/-- **Отчёт доходит целиком:** части, приставленные друг к другу, дают исходный текст. -/
theorem split_loses_nothing (limit : Nat) (h : 2 ≤ limit) (text : List Char) :
    (split limit h text).flatten = text := by
  induction text using split.induct limit h with
  | case1 => simp [split]
  | case2 text ht ih => rw [split]; simp [ht, ih, next_append]

/-- **Каждое сообщение влезает в лимит** и не пустое. -/
theorem split_fits (limit : Nat) (h : 2 ≤ limit) (text : List Char) :
    ∀ part ∈ split limit h text, size part ≤ limit ∧ part ≠ [] := by
  induction text using split.induct limit h with
  | case1 => simp [split]
  | case2 text ht ih =>
    rw [split]
    simp only [ht, ↓reduceDIte, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨next_size limit text, next_ne_nil h ht⟩, ih⟩

/-- Есть что показать: Telegram не принимает сообщения из одних пробелов. -/
def visible (text : List Char) : Bool := text.any (!·.isWhitespace)

/-- **Видимый текст не превращается в тишину:** хотя бы одна часть тоже видимая. -/
theorem split_stays_visible (limit : Nat) (h : 2 ≤ limit) (text : List Char)
    (seen : visible text = true) : ∃ part ∈ split limit h text, visible part = true := by
  rw [← split_loses_nothing limit h text] at seen
  simpa only [visible, List.any_flatten, List.any_eq_true] using seen

def messageLimit : Nat := 4096

def messages (text : String) : List String :=
  (split messageLimit (by decide) text.toList).map String.ofList

end LaundryBot.Split
