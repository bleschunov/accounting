import LaundryBot.Calc

/-!
Что Claude может записать в «Журнал прачечной», а что нет.

В Google у сессии только чтение. Пишет она инструментом `write`, а он спрашивает разрешения здесь:
`check` видит таблицу до записи и все правки сразу. Одна плохая правка — не записывается ничего.
-/

namespace LaundryBot.Table

inductive Sheet where
  | journal | prices | questions
  deriving DecidableEq, Hashable, Repr

/-- Строки считаются с 1, как в таблице. Столбцы с 0: A — 0, B — 1. -/
structure Cell where
  sheet : Sheet
  row : Nat
  col : Nat
  deriving DecidableEq, Hashable, Repr

inductive Value where
  | empty
  | number (value : Rat)
  | text (value : String)
  deriving DecidableEq

abbrev Table := Cell → Value

structure Edit where
  cell : Cell
  value : Value
  /-- Как показать число: `=10*200+12*100`. -/
  formula : Option String := none

/-- Таблица после правок. -/
def apply (t : Table) (edits : List Edit) : Table := fun c =>
  match edits.find? (·.cell = c) with
  | some e => e.value
  | none => t c

/-! ## Сходится ли сумма -/

structure Price where
  client : String
  since : Rat
  first : Rat
  second : Rat
  minimum : Rat

/-- Пустая ячейка считается нулём, «?» и другой текст — не число. -/
def amount : Value → Option Rat
  | .empty => some 0
  | .number q => some q
  | .text _ => none

def priceAt (t : Table) (row : Nat) : Option Price :=
  match t ⟨.prices, row, 0⟩, t ⟨.prices, row, 1⟩ with
  | .text client, .number since => do
    return { client, since, first := ← amount (t ⟨.prices, row, 2⟩)
             second := ← amount (t ⟨.prices, row, 3⟩), minimum := ← amount (t ⟨.prices, row, 4⟩) }
  | _, _ => none

/-- Формулы таблицы видят «Цены» по 200-ю строку. -/
def prices (t : Table) : List Price := (List.range' 4 197).filterMap (priceAt t)

/-- Цена, которая действовала в этот день. Две цены с одной даты — неясность, а не цена. -/
def priceOn (ps : List Price) (client : String) (date : Rat) : Option Price :=
  let past := ps.filter fun p => p.client = client ∧ p.since ≤ date
  match past.filter fun p => past.all (·.since ≤ p.since) with
  | [p] => some p
  | _ => none

/-- Сумма заказа, как её считает столбец F. -/
def total (ps : List Price) (t : Table) (row : Nat) : Option Rat :=
  match t ⟨.journal, row, 0⟩, t ⟨.journal, row, 1⟩ with
  | .number date, .text client => do
    let first ← amount (t ⟨.journal, row, 2⟩)
    let second ← amount (t ⟨.journal, row, 3⟩)
    let extra ← amount (t ⟨.journal, row, 4⟩)
    let p ← priceOn ps client date
    let sum := max (first * p.first + second * p.second + extra) p.minimum
    if sum = 0 then none else some sum
  | _, _ => none

/-- Сумма посчиталась и с точностью до копейки равна сумме из тетради. -/
def Balanced (ps : List Price) (t : Table) (row : Nat) : Prop :=
  ∃ sum notebook, total ps t row = some sum ∧ t ⟨.journal, row, 6⟩ = .number notebook ∧
    sum - notebook < 1 / 200 ∧ notebook - sum < 1 / 200

def balanced (ps : List Price) (t : Table) (row : Nat) : Bool :=
  match total ps t row, t ⟨.journal, row, 6⟩ with
  | some sum, .number notebook => sum - notebook < 1 / 200 ∧ notebook - sum < 1 / 200
  | _, _ => false

def starts (value : Value) (start : String) : Bool :=
  match value with
  | .text s => s.startsWith start
  | _ => false

/-- Жёлтое в таблице: «?» вместо числа или примечание «Проверить…». -/
def yellow (t : Table) (row : Nat) : Bool :=
  [2, 3, 4, 6].any (fun col => t ⟨.journal, row, col⟩ = .text "?")
    || starts (t ⟨.journal, row, 8⟩) "Проверить"

def journalColumns : List Nat := [0, 1, 2, 3, 4, 6, 8]

def blank (t : Table) (row : Nat) : Bool :=
  journalColumns.all fun col => t ⟨.journal, row, col⟩ = .empty

def rowOk (ps : List Price) (t : Table) (row : Nat) : Bool :=
  blank t row || yellow t row || balanced ps t row

/-- Дальше этой строки в «Журнале» нет формул. -/
def journalRows : List Nat := List.range' 2 2000

/-! ## Что можно менять -/

/-- Ячейки, которые заполняет человек или бот. В остальных формулы, заголовки и чужие листы. -/
def writable (c : Cell) : Bool :=
  match c.sheet with
  | .journal => 2 ≤ c.row && c.row ≤ 2001 && journalColumns.contains c.col
  | .prices => 4 ≤ c.row && c.row ≤ 200 && c.col ≤ 7
  | .questions => 6 ≤ c.row && c.row ≤ 1000 && [0, 1, 2, 3, 4, 6, 7].contains c.col

/-- Запись под вопросом: её бот поставил сам и может снять. -/
def unsure (c : Cell) : Value → Bool
  | .text s =>
    match c.sheet with
    | .journal => s = "?" || (c.col = 8 && s.startsWith "Проверить")
    | .prices => c.col = 5 && ["роверить", "вычислена", "неуверенно"].any (s.contains ·)
    | .questions => false
  | _ => false

/-- Дописать в конец: варианты имени клиента, новые случаи в вопросе. -/
def appended (c : Cell) (old new : Value) : Bool :=
  match old, new with
  | .text a, .text b =>
    b.startsWith a && match c.sheet with
      | .prices => c.col = 7
      | .questions => [1, 2, 6].contains c.col
      | .journal => false
  | _, _ => false

/-- Ответы, которые бот пишет сам. Права менять записи они не дают. -/
def ownAnswer (v : Value) : Bool :=
  starts v "Подтвердилось по тетради" || starts v "Исправлено в таблице"

/-- Человек ответил на этот вопрос, а ответ ещё не внесён. -/
def answeredAt (t : Table) (question : Int) (row : Nat) : Bool :=
  t ⟨.questions, row, 0⟩ = .number question && t ⟨.questions, row, 3⟩ ≠ .empty
    && !ownAnswer (t ⟨.questions, row, 3⟩) && t ⟨.questions, row, 4⟩ = .empty

def answered (t : Table) (question : Option Int) : Bool :=
  match question with
  | none => false
  | some question => (List.range' 6 995).any (answeredAt t question)

/-- Можно ли поверх `old` записать `new`. -/
def mayReplace (allowed : Bool) (c : Cell) (old new : Value) : Bool :=
  old = .empty || new = old || unsure c old || appended c old new
    || (allowed && new ≠ .empty && c.sheet ≠ .questions)

/-- На листе «Вопросы» бот не отвечает за человека и не закрывает вопрос без ответа. -/
def honest (after : Table) (e : Edit) : Bool :=
  match e.cell.sheet, e.cell.col with
  | .questions, 3 => ownAnswer e.value || e.value = .empty
  | .questions, 4 => e.value = .text "да" && after ⟨.questions, e.cell.row, 3⟩ ≠ .empty
  | _, _ => true

def Sheet.name : Sheet → String
  | .journal => "Журнал"
  | .prices => "Цены"
  | .questions => "Вопросы"

def Cell.name (c : Cell) : String :=
  s!"{c.sheet.name}!{Char.ofNat (65 + c.col)}{c.row}"

def edited (edits : List Edit) (row : Nat) : Bool :=
  edits.any fun e => e.cell.sheet = .journal && e.cell.row = row

def explain (ps : List Price) (t : Table) (row : Nat) : String :=
  let counted := match total ps t row with
    | some sum => s!"по таблице выходит {String.ofList (Calc.render (Calc.units sum))} ₽"
    | none => "сумма не считается: нет даты, веса, клиента или его цены в «Ценах»"
  s!"Журнал, строка {row}: {counted}, это не сходится с суммой тетради в столбце G. Перечитай строку. \
    Если в тетради так и есть, начни примечание (столбец I) со слова «Проверить» и заведи вопрос."

/-- Разрешает записать все правки или объясняет, что не так. -/
def check (t : Table) (question : Option Int) (edits : List Edit) : Except String Unit :=
  let after := apply t edits
  let allowed := answered t question
  let old := prices t
  let new := prices after
  if ¬ (edits.map (·.cell)).Nodup then .error "Одна ячейка указана дважды" else
  match edits.find? fun e => !writable e.cell with
  | some e => .error s!"{e.cell.name}: сюда писать нельзя, там формула, заголовок или конец таблицы"
  | none =>
  match edits.find? fun e => !mayReplace allowed e.cell (t e.cell) e.value with
  | some e => .error <| s!"{e.cell.name}: здесь уже есть запись. Стереть её нельзя, а изменить можно \
      только по ответу человека: укажи в question номер вопроса, на который он ответил и у которого \
      в столбце E ещё нет «да»."
  | none =>
  match edits.find? fun e => !honest after e with
  | some e => .error <| s!"{e.cell.name}: в «Ответ» бот пишет только «Подтвердилось по тетради: …» или \
      «Исправлено в таблице», а «да» ставит, когда ответ есть"
  | none =>
  match journalRows.find? fun r => !rowOk new after r && (edited edits r || rowOk old t r) with
  | some r => .error (explain new after r)
  | none => .ok ()

/-! ## Доказательства -/

theorem balanced_iff (ps : List Price) (t : Table) (row : Nat) :
    balanced ps t row = true ↔ Balanced ps t row := by
  unfold balanced Balanced
  cases total ps t row <;> cases t ⟨.journal, row, 6⟩ <;> simp

/-- Всё, что известно о разрешённых правках. -/
theorem check_ok {t : Table} {question : Option Int} {edits : List Edit}
    (h : check t question edits = .ok ()) :
    (∀ e ∈ edits, writable e.cell = true) ∧
    (∀ e ∈ edits, mayReplace (answered t question) e.cell (t e.cell) e.value = true) ∧
    (∀ e ∈ edits, honest (apply t edits) e = true) ∧
    (∀ r ∈ journalRows, rowOk (prices (apply t edits)) (apply t edits) r = true ∨
      (edited edits r = false ∧ rowOk (prices t) t r = false)) := by
  unfold check at h
  simp only at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i h1
      split at h
      · contradiction
      · rename_i h2
        split at h
        · contradiction
        · rename_i h3
          split at h
          · contradiction
          · rename_i h4
            simp only [List.find?_eq_none, Bool.not_eq_true, Bool.not_eq_false'] at h1 h2 h3
            refine ⟨h1, h2, h3, fun r hr => ?_⟩
            have := List.find?_eq_none.mp h4 r hr
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at this
            cases hn : rowOk (prices (apply t edits)) (apply t edits) r <;> simp_all

/-- Ячейка либо не тронута, либо в неё пишет разрешённая правка. -/
theorem changed {t : Table} {question : Option Int} {edits : List Edit}
    (h : check t question edits = .ok ()) (c : Cell) :
    apply t edits c = t c ∨ (writable c = true ∧
      mayReplace (answered t question) c (t c) (apply t edits c) = true ∧
      ∃ e ∈ edits, e.cell = c ∧ e.value = apply t edits c) := by
  obtain ⟨h1, h2, -, -⟩ := check_ok h
  unfold apply
  split
  · rename_i e he
    have mem := List.mem_of_find?_eq_some he
    have hc : e.cell = c := by simpa using List.find?_some he
    subst hc
    exact .inr ⟨h1 e mem, h2 e mem, e, mem, rfl, rfl⟩
  · exact .inl rfl

/--
**Старые записи нельзя стереть.** Если в ячейке что-то было и это не пометка самого бота
(«?», «Проверить…», сомнение в «Ценах»), то после записи она не пустая.
-/
theorem nothing_is_erased {t : Table} {question : Option Int} {edits : List Edit}
    (h : check t question edits = .ok ()) (c : Cell) (was : t c ≠ .empty)
    (sure : unsure c (t c) = false) : apply t edits c ≠ .empty := by
  rcases changed h c with same | ⟨-, may, -⟩
  · rwa [same]
  · intro gone
    rw [gone] at may
    unfold mayReplace appended at may
    cases ht : t c <;> simp_all

/--
**Старую запись меняет только человек.** Она остаётся как была, дополняется в конце или меняется
потому, что на листе «Вопросы» есть ещё не внесённый ответ человека.
-/
theorem only_people_change_records {t : Table} {question : Option Int} {edits : List Edit}
    (h : check t question edits = .ok ()) (c : Cell) (was : t c ≠ .empty)
    (sure : unsure c (t c) = false) :
    apply t edits c = t c ∨ appended c (t c) (apply t edits c) = true ∨
      ∃ number row, question = some number ∧ answeredAt t number row = true := by
  rcases changed h c with same | ⟨-, may, -⟩
  · exact .inl same
  · simp only [mayReplace, sure, was, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      false_or, Bool.false_eq_true, or_false] at may
    rcases may with (same | more) | ⟨⟨yes, -⟩, -⟩
    · exact .inl same
    · exact .inr (.inl more)
    · refine .inr (.inr ?_)
      unfold answered at yes
      split at yes
      · contradiction
      · rename_i number
        obtain ⟨row, -, hr⟩ := List.any_eq_true.mp yes
        exact ⟨number, row, rfl, hr⟩

/-- **Ответы человека неприкосновенны,** даже когда бот вносит другой ответ. -/
theorem answers_are_kept {t : Table} {question : Option Int} {edits : List Edit}
    (h : check t question edits = .ok ()) (row : Nat) (was : t ⟨.questions, row, 3⟩ ≠ .empty) :
    apply t edits ⟨.questions, row, 3⟩ = t ⟨.questions, row, 3⟩ := by
  rcases changed h ⟨.questions, row, 3⟩ with same | ⟨-, may, -⟩
  · exact same
  · have hu : unsure ⟨.questions, row, 3⟩ (t ⟨.questions, row, 3⟩) = false := by
      unfold unsure; split <;> rfl
    have ha : appended ⟨.questions, row, 3⟩ (t ⟨.questions, row, 3⟩)
        (apply t edits ⟨.questions, row, 3⟩) = false := by
      unfold appended; split <;> simp
    simpa [mayReplace, hu, ha, was] using may

/--
**Бот не отвечает сам себе.** Новый ответ, который он записал, не даёт права менять записи.
-/
theorem no_forged_answers {t : Table} {question : Option Int} {edits : List Edit}
    (h : check t question edits = .ok ()) (number : Int) (row : Nat)
    (was : t ⟨.questions, row, 3⟩ = .empty) : answeredAt (apply t edits) number row = false := by
  rcases changed h ⟨.questions, row, 3⟩ with same | ⟨-, -, e, he, hc, hv⟩
  · simp [answeredAt, same, was]
  · have := (check_ok h).2.2.1 e he
    simp only [honest, hc] at this
    rw [hv] at this
    unfold answeredAt
    cases hown : ownAnswer (apply t edits ⟨.questions, row, 3⟩) <;> simp_all

/-- **Формулы, заголовки и конец таблицы не трогаются.** -/
theorem formulas_are_kept {t : Table} {question : Option Int} {edits : List Edit}
    (h : check t question edits = .ok ()) (c : Cell) (protected_ : writable c = false) :
    apply t edits c = t c := by
  rcases changed h c with same | ⟨hw, -, -⟩
  · exact same
  · simp [protected_] at hw

/-- Строка в порядке: пустая, жёлтая или сумма сходится с тетрадью. -/
def Fine (t : Table) (row : Nat) : Prop :=
  blank t row = true ∨ yellow t row = true ∨ Balanced (prices t) t row

theorem rowOk_iff (t : Table) (row : Nat) : rowOk (prices t) t row = true ↔ Fine t row := by
  simp [rowOk, Fine, balanced_iff, or_assoc]

/-- **Строка с несходящейся суммой не запишется без жёлтой пометки.** -/
theorem sums_match_or_yellow {t : Table} {question : Option Int} {edits : List Edit}
    (h : check t question edits = .ok ()) (e : Edit) (he : e ∈ edits)
    (journal : e.cell.sheet = .journal) : Fine (apply t edits) e.cell.row := by
  obtain ⟨h1, -, -, h4⟩ := check_ok h
  have hw := h1 e he
  have hr : e.cell.row ∈ journalRows := by
    simp only [writable, journal, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [journalRows, List.mem_range'_1]
    omega
  have touched : edited edits e.cell.row = true :=
    List.any_eq_true.mpr ⟨e, he, by simp [journal]⟩
  rcases h4 _ hr with ok | ⟨no, -⟩
  · exact (rowOk_iff _ _).mp ok
  · simp [touched] at no

/--
**Порядок не портится и в остальных строках.** Если строка была в порядке, а бот, например, поправил
цену, строка останется в порядке. Иначе он обязан пометить и её.
-/
theorem fine_rows_stay_fine {t : Table} {question : Option Int} {edits : List Edit}
    (h : check t question edits = .ok ()) (row : Nat) (hr : row ∈ journalRows) (fine : Fine t row) :
    Fine (apply t edits) row := by
  rcases (check_ok h).2.2.2 row hr with ok | ⟨-, was⟩
  · exact (rowOk_iff _ _).mp ok
  · rw [(rowOk_iff _ _).mpr fine] at was; contradiction

end LaundryBot.Table
