/-!
Калькулятор для сессии Claude: числа, +, -, *, / и скобки.

Считает в обыкновенных дробях, поэтому внутри погрешности нет совсем. Округление одно, в самом конце,
до четырёх знаков после точки.
-/

namespace LaundryBot.Calc

inductive Token where
  | num (value : Rat)
  | add | sub | mul | div | opening | closing
  deriving DecidableEq

inductive Expr where
  | num (value : Rat)
  | neg (a : Expr)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | div (a b : Expr)

/-- Точное значение. `none` — деление на ноль. -/
def Expr.eval : Expr → Option Rat
  | num value => some value
  | neg a => return -(← a.eval)
  | add a b => return (← a.eval) + (← b.eval)
  | sub a b => return (← a.eval) - (← b.eval)
  | mul a b => return (← a.eval) * (← b.eval)
  | div a b => do
    let b ← b.eval
    if b = 0 then none else return (← a.eval) / b

/-! ## Разбор -/

/-- Число из цифр и не более чем одной точки. -/
def number (text : List Char) : Option Rat :=
  let whole := text.takeWhile Char.isDigit
  match text.dropWhile Char.isDigit with
  | [] => if whole = [] then none else some (Nat.ofDigitChars 10 whole 0 : Nat)
  | '.' :: part =>
    if part.all Char.isDigit ∧ whole ++ part ≠ [] then
      some (mkRat (Nat.ofDigitChars 10 (whole ++ part) 0) (10 ^ part.length))
    else none
  | _ => none

def inNumber (c : Char) : Bool := c.isDigit || c == '.'

def tokens : List Char → Option (List Token)
  | [] => some []
  | c :: rest =>
    if inNumber c then do
      let value ← number (c :: rest.takeWhile inNumber)
      return .num value :: (← tokens (rest.dropWhile inNumber))
    else if c.isWhitespace then tokens rest
    else do
      let sign ← match c with
        | '+' => some Token.add | '-' => some .sub | '*' => some .mul | '/' => some .div
        | '(' => some .opening | ')' => some .closing | _ => none
      return sign :: (← tokens rest)
termination_by text => text.length
decreasing_by
  · have := (List.dropWhile_suffix inNumber (l := rest)).length_le
    simp only [List.length_cons]; omega
  all_goals simp

/-!
Грамматика — то, *что* должен понимать калькулятор: умножение и деление раньше сложения и
вычитания, равные по старшинству действия слева направо.
-/
mutual
inductive Sum : List Token → Expr → Prop
  | one {ts e} : Product ts e → Sum ts e
  | add {l r a b} : Sum l a → Product r b → Sum (l ++ .add :: r) (.add a b)
  | sub {l r a b} : Sum l a → Product r b → Sum (l ++ .sub :: r) (.sub a b)
inductive Product : List Token → Expr → Prop
  | one {ts e} : Atom ts e → Product ts e
  | mul {l r a b} : Product l a → Atom r b → Product (l ++ .mul :: r) (.mul a b)
  | div {l r a b} : Product l a → Atom r b → Product (l ++ .div :: r) (.div a b)
inductive Atom : List Token → Expr → Prop
  | num {value} : Atom [.num value] (.num value)
  | neg {ts e} : Atom ts e → Atom (.sub :: ts) (.neg e)
  | parens {ts e} : Sum ts e → Atom (.opening :: ts ++ [.closing]) e
end

/-! Разбор — то, *как* он это делает. `fuel` нужен, чтобы Lean видел, что рекурсия конечна. -/
mutual
def sum (fuel : Nat) (ts : List Token) : Option (Expr × List Token) :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    let (a, rest) ← product fuel ts
    sumLoop fuel a rest
def sumLoop (fuel : Nat) (a : Expr) (ts : List Token) : Option (Expr × List Token) :=
  match fuel, ts with
  | 0, _ => none
  | fuel + 1, .add :: ts => do
    let (b, rest) ← product fuel ts
    sumLoop fuel (.add a b) rest
  | fuel + 1, .sub :: ts => do
    let (b, rest) ← product fuel ts
    sumLoop fuel (.sub a b) rest
  | _ + 1, ts => some (a, ts)
def product (fuel : Nat) (ts : List Token) : Option (Expr × List Token) :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    let (a, rest) ← atom fuel ts
    productLoop fuel a rest
def productLoop (fuel : Nat) (a : Expr) (ts : List Token) : Option (Expr × List Token) :=
  match fuel, ts with
  | 0, _ => none
  | fuel + 1, .mul :: ts => do
    let (b, rest) ← atom fuel ts
    productLoop fuel (.mul a b) rest
  | fuel + 1, .div :: ts => do
    let (b, rest) ← atom fuel ts
    productLoop fuel (.div a b) rest
  | _ + 1, ts => some (a, ts)
def atom (fuel : Nat) (ts : List Token) : Option (Expr × List Token) :=
  match fuel, ts with
  | _ + 1, .num value :: rest => some (.num value, rest)
  | fuel + 1, .sub :: ts => do
    let (a, rest) ← atom fuel ts
    return (.neg a, rest)
  | fuel + 1, .opening :: ts => do
    let (a, rest) ← sum fuel ts
    match rest with
    | .closing :: rest => return (a, rest)
    | _ => none
  | _, _ => none
end

def parse (ts : List Token) : Option Expr :=
  match sum (4 * ts.length + 4) ts with
  | some (e, []) => some e
  | _ => none

theorem parser_sound (fuel : Nat) :
    (∀ ts e rest, sum fuel ts = some (e, rest) → ∃ used, ts = used ++ rest ∧ Sum used e) ∧
    (∀ ts a e rest pre, Sum pre a → sumLoop fuel a ts = some (e, rest) →
      ∃ used, ts = used ++ rest ∧ Sum (pre ++ used) e) ∧
    (∀ ts e rest, product fuel ts = some (e, rest) → ∃ used, ts = used ++ rest ∧ Product used e) ∧
    (∀ ts a e rest pre, Product pre a → productLoop fuel a ts = some (e, rest) →
      ∃ used, ts = used ++ rest ∧ Product (pre ++ used) e) ∧
    (∀ ts e rest, atom fuel ts = some (e, rest) → ∃ used, ts = used ++ rest ∧ Atom used e) := by
  induction fuel with
  | zero => simp [sum, sumLoop, product, productLoop, atom]
  | succ fuel ih =>
    obtain ⟨hsum, hsumLoop, hproduct, hproductLoop, hatom⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ts e rest h
      simp only [sum, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨a, mid, h1, h2⟩ := h
      obtain ⟨u, rfl, hu⟩ := hproduct _ _ _ h1
      obtain ⟨v, rfl, hv⟩ := hsumLoop _ _ _ _ _ (.one hu) h2
      exact ⟨u ++ v, by simp, hv⟩
    · intro ts a e rest pre hpre h
      unfold sumLoop at h
      split at h
      · contradiction
      · rename_i heq; cases heq
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
        obtain ⟨b, mid, h1, h2⟩ := h
        obtain ⟨u, rfl, hu⟩ := hproduct _ _ _ h1
        obtain ⟨v, rfl, hv⟩ := hsumLoop _ _ _ _ _ (.add hpre hu) h2
        exact ⟨.add :: u ++ v, by simp, by simpa using hv⟩
      · rename_i heq; cases heq
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
        obtain ⟨b, mid, h1, h2⟩ := h
        obtain ⟨u, rfl, hu⟩ := hproduct _ _ _ h1
        obtain ⟨v, rfl, hv⟩ := hsumLoop _ _ _ _ _ (.sub hpre hu) h2
        exact ⟨.sub :: u ++ v, by simp, by simpa using hv⟩
      · cases h; exact ⟨[], rfl, by simpa using hpre⟩
    · intro ts e rest h
      simp only [product, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨a, mid, h1, h2⟩ := h
      obtain ⟨u, rfl, hu⟩ := hatom _ _ _ h1
      obtain ⟨v, rfl, hv⟩ := hproductLoop _ _ _ _ _ (.one hu) h2
      exact ⟨u ++ v, by simp, hv⟩
    · intro ts a e rest pre hpre h
      unfold productLoop at h
      split at h
      · contradiction
      · rename_i heq; cases heq
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
        obtain ⟨b, mid, h1, h2⟩ := h
        obtain ⟨u, rfl, hu⟩ := hatom _ _ _ h1
        obtain ⟨v, rfl, hv⟩ := hproductLoop _ _ _ _ _ (.mul hpre hu) h2
        exact ⟨.mul :: u ++ v, by simp, by simpa using hv⟩
      · rename_i heq; cases heq
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
        obtain ⟨b, mid, h1, h2⟩ := h
        obtain ⟨u, rfl, hu⟩ := hatom _ _ _ h1
        obtain ⟨v, rfl, hv⟩ := hproductLoop _ _ _ _ _ (.div hpre hu) h2
        exact ⟨.div :: u ++ v, by simp, by simpa using hv⟩
      · cases h; exact ⟨[], rfl, by simpa using hpre⟩
    · intro ts e rest h
      unfold atom at h
      split at h
      · cases h; exact ⟨[_], rfl, .num⟩
      · rename_i heq; cases heq
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
        obtain ⟨a, mid, h1, h2⟩ := h
        cases h2
        obtain ⟨u, rfl, hu⟩ := hatom _ _ _ h1
        exact ⟨.sub :: u, rfl, .neg hu⟩
      · rename_i heq; cases heq
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
        obtain ⟨a, mid, h1, h2⟩ := h
        split at h2
        · cases h2
          obtain ⟨u, rfl, hu⟩ := hsum _ _ _ h1
          exact ⟨.opening :: u ++ [.closing], by simp, .parens hu⟩
        · contradiction
      · contradiction

/-- **Порядок действий соблюдён.** Если пример разобран, то строго по грамматике и весь целиком. -/
theorem parse_follows_grammar (ts : List Token) (e : Expr) (h : parse ts = some e) : Sum ts e := by
  unfold parse at h
  split at h
  · rename_i heq
    cases h
    obtain ⟨used, rfl, hu⟩ := (parser_sound _).1 _ _ _ heq
    simpa using hu
  · contradiction

/-! Больший запас `fuel` ответа не меняет. -/
theorem fuel_grows (fuel : Nat) :
    (∀ ts r, sum fuel ts = some r → sum (fuel + 1) ts = some r) ∧
    (∀ ts a r, sumLoop fuel a ts = some r → sumLoop (fuel + 1) a ts = some r) ∧
    (∀ ts r, product fuel ts = some r → product (fuel + 1) ts = some r) ∧
    (∀ ts a r, productLoop fuel a ts = some r → productLoop (fuel + 1) a ts = some r) ∧
    (∀ ts r, atom fuel ts = some r → atom (fuel + 1) ts = some r) := by
  induction fuel with
  | zero => simp [sum, sumLoop, product, productLoop, atom]
  | succ fuel ih =>
    obtain ⟨hsum, hsumLoop, hproduct, hproductLoop, hatom⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ts r h
      rw [sum] at h ⊢
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h ⊢
      obtain ⟨a, mid, h1, h2⟩ := h
      exact ⟨a, mid, hproduct _ _ h1, hsumLoop _ _ _ h2⟩
    · intro ts a r h
      unfold sumLoop at h ⊢
      split at h
      · contradiction
      · rename_i heq; cases heq
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h ⊢
        obtain ⟨b, mid, h1, h2⟩ := h
        exact ⟨b, mid, hproduct _ _ h1, hsumLoop _ _ _ h2⟩
      · rename_i heq; cases heq
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h ⊢
        obtain ⟨b, mid, h1, h2⟩ := h
        exact ⟨b, mid, hproduct _ _ h1, hsumLoop _ _ _ h2⟩
      · exact h
    · intro ts r h
      rw [product] at h ⊢
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h ⊢
      obtain ⟨a, mid, h1, h2⟩ := h
      exact ⟨a, mid, hatom _ _ h1, hproductLoop _ _ _ h2⟩
    · intro ts a r h
      unfold productLoop at h ⊢
      split at h
      · contradiction
      · rename_i heq; cases heq
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h ⊢
        obtain ⟨b, mid, h1, h2⟩ := h
        exact ⟨b, mid, hatom _ _ h1, hproductLoop _ _ _ h2⟩
      · rename_i heq; cases heq
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h ⊢
        obtain ⟨b, mid, h1, h2⟩ := h
        exact ⟨b, mid, hatom _ _ h1, hproductLoop _ _ _ h2⟩
      · exact h
    · intro ts r h
      unfold atom at h ⊢
      split at h
      · simpa using h
      · rename_i heq; cases heq
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h ⊢
        obtain ⟨a, mid, h1, h2⟩ := h
        exact ⟨a, mid, hatom _ _ h1, h2⟩
      · rename_i heq; cases heq
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h ⊢
        obtain ⟨a, mid, h1, h2⟩ := h
        exact ⟨a, mid, hsum _ _ h1, h2⟩
      · contradiction

theorem more_fuel {n m : Nat} (h : n ≤ m) :
    (∀ ts r, product n ts = some r → product m ts = some r) ∧
    (∀ ts a r, sumLoop n a ts = some r → sumLoop m a ts = some r) ∧
    (∀ ts a r, productLoop n a ts = some r → productLoop m a ts = some r) := by
  induction h with
  | refl => exact ⟨fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩
  | step _ ih =>
    rename_i m _
    have := fuel_grows m
    exact ⟨fun _ _ h => this.2.2.1 _ _ (ih.1 _ _ h), fun _ _ _ h => this.2.1 _ _ _ (ih.2.1 _ _ _ h),
      fun _ _ _ h => this.2.2.2.1 _ _ _ (ih.2.2 _ _ _ h)⟩

/-- Дальше не стоит `*` или `/`, поэтому произведение на этом месте закончилось. -/
def Stops : List Token → Prop
  | .mul :: _ => False
  | .div :: _ => False
  | _ => True

theorem productLoop_stops {rest : List Token} (h : Stops rest) (n : Nat) (e : Expr) :
    productLoop (n + 1) e rest = some (e, rest) := by
  unfold productLoop
  split <;> simp_all [Stops]

mutual
theorem sum_complete {ts : List Token} {e : Expr} (h : Sum ts e) {rest : List Token}
    (stops : Stops rest) {n : Nat} {r : Expr × List Token} (after : sumLoop n e rest = some r)
    {m : Nat} (hm : n + 4 * ts.length ≤ m) : sum m (ts ++ rest) = some r := by
  match h with
  | .one h =>
    have := product_length h
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have now := product_complete h (productLoop_stops stops 0 e) (m := m) (by omega)
    simp only [sum, now, Option.bind_eq_bind, Option.bind_some]
    exact (more_fuel (by omega)).2.1 _ _ _ after
  | .add (l := l) (r := q) (a := a) (b := b) hl hr =>
    simp only [List.length_append, List.length_cons] at hm
    have := product_length hr
    rw [List.append_assoc, List.cons_append]
    refine sum_complete hl (n := n + 4 * q.length + 1) (by trivial) ?_ (by omega)
    have now := product_complete hr (productLoop_stops stops 0 b) (m := n + 4 * q.length) (by omega)
    simp only [sumLoop, now, Option.bind_eq_bind, Option.bind_some]
    exact (more_fuel (by omega)).2.1 _ _ _ after
  | .sub (l := l) (r := q) (a := a) (b := b) hl hr =>
    simp only [List.length_append, List.length_cons] at hm
    have := product_length hr
    rw [List.append_assoc, List.cons_append]
    refine sum_complete hl (n := n + 4 * q.length + 1) (by trivial) ?_ (by omega)
    have now := product_complete hr (productLoop_stops stops 0 b) (m := n + 4 * q.length) (by omega)
    simp only [sumLoop, now, Option.bind_eq_bind, Option.bind_some]
    exact (more_fuel (by omega)).2.1 _ _ _ after
theorem product_complete {ts : List Token} {e : Expr} (h : Product ts e) {rest : List Token}
    {n : Nat} {r : Expr × List Token} (after : productLoop n e rest = some r)
    {m : Nat} (hm : n + 4 * ts.length ≤ m + 2) : product m (ts ++ rest) = some r := by
  match h with
  | .one h =>
    have := atom_length h
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have now := atom_complete h rest (m := m) (by omega)
    simp only [product, now, Option.bind_eq_bind, Option.bind_some]
    exact (more_fuel (by omega)).2.2 _ _ _ after
  | .mul (l := l) (r := q) (a := a) (b := b) hl hr =>
    simp only [List.length_append, List.length_cons] at hm
    have := atom_length hr
    rw [List.append_assoc, List.cons_append]
    refine product_complete hl (n := n + 4 * q.length + 1) ?_ (by omega)
    have now := atom_complete hr rest (m := n + 4 * q.length) (by omega)
    simp only [productLoop, now, Option.bind_eq_bind, Option.bind_some]
    exact (more_fuel (by omega)).2.2 _ _ _ after
  | .div (l := l) (r := q) (a := a) (b := b) hl hr =>
    simp only [List.length_append, List.length_cons] at hm
    have := atom_length hr
    rw [List.append_assoc, List.cons_append]
    refine product_complete hl (n := n + 4 * q.length + 1) ?_ (by omega)
    have now := atom_complete hr rest (m := n + 4 * q.length) (by omega)
    simp only [productLoop, now, Option.bind_eq_bind, Option.bind_some]
    exact (more_fuel (by omega)).2.2 _ _ _ after
theorem atom_complete {ts : List Token} {e : Expr} (h : Atom ts e) (rest : List Token)
    {m : Nat} (hm : 4 * ts.length ≤ m + 3) : atom m (ts ++ rest) = some (e, rest) := by
  match h with
  | .num =>
    simp only [List.length_singleton] at hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp [atom]
  | .neg h =>
    simp only [List.length_cons] at hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp [atom, atom_complete h rest (m := m) (by omega)]
  | .parens (ts := inner) (e := e) h =>
    simp only [List.length_append, List.length_cons, List.length_nil] at hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have now := sum_complete h (rest := .closing :: rest) (by trivial) (n := 1)
      (r := (e, .closing :: rest)) (by simp [sumLoop]) (m := m) (by omega)
    simp [atom, now]
theorem product_length {ts : List Token} {e : Expr} (h : Product ts e) : 1 ≤ ts.length := by
  match h with
  | .one h => exact atom_length h
  | .mul _ _ => simp; omega
  | .div _ _ => simp; omega
theorem atom_length {ts : List Token} {e : Expr} (h : Atom ts e) : 1 ≤ ts.length := by
  match h with
  | .num => simp
  | .neg _ => simp
  | .parens _ => simp
end

/-- **Калькулятор понимает любой правильный пример,** какой бы длины и вложенности он ни был. -/
theorem every_example_is_understood (ts : List Token) (e : Expr) (h : Sum ts e) :
    parse ts = some e := by
  have := sum_complete h (rest := []) (by trivial) (n := 1) (r := (e, [])) (by simp [sumLoop])
    (m := 4 * ts.length + 4) (by omega)
  simp only [List.append_nil] at this
  simp [parse, this]

/-- **У примера одно прочтение:** грамматика не допускает двух разных разборов. -/
theorem one_reading (ts : List Token) (a b : Expr) (ha : Sum ts a) (hb : Sum ts b) : a = b := by
  have := every_example_is_understood ts a ha
  rw [every_example_is_understood ts b hb] at this
  exact (Option.some.inj this).symm

/-! ## Ответ -/

/-- Ближайшее целое число десятитысячных. -/
def units (q : Rat) : Int := (q * 10000 + 1 / 2).floor

/-- **Округление не дальше половины последнего знака.** -/
theorem units_close (q : Rat) :
    q - 1 / 20000 < (units q : Rat) / 10000 ∧ (units q : Rat) / 10000 ≤ q + 1 / 20000 := by
  have lower := Rat.floor_le (q * 10000 + 1 / 2)
  have upper := Rat.lt_floor_add_one (q * 10000 + 1 / 2)
  simp only [Rat.intCast_add] at upper
  unfold units
  constructor <;> grind

/-- **Ответ с четырьмя знаками или меньше не округляется вовсе.** Копейки не теряются. -/
theorem units_exact (n : Int) : units ((n : Rat) / 10000) = n := by
  unfold units
  have : (n : Rat) / 10000 * 10000 + 1 / 2 = 1 / 2 + (n : Rat) := by grind
  rw [this, Rat.floor_add_intCast]
  have : (1 / 2 : Rat).floor = 0 := by decide +kernel
  omega

/-- Цифры дроби `m / 10^k` без нулей в конце. -/
def fraction : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, m => if m = 0 then [] else (m / 10 ^ k).digitChar :: fraction k (m % 10 ^ k)

def render (n : Int) : List Char :=
  let part := fraction 4 (n.natAbs % 10000)
  (if n < 0 then ['-'] else []) ++ Nat.toDigits 10 (n.natAbs / 10000)
    ++ (if part = [] then [] else '.' :: part)

theorem fraction_value (k m : Nat) (h : m < 10 ^ k) :
    (fraction k m).length ≤ k ∧ (∀ c ∈ fraction k m, c.isDigit) ∧
      Nat.ofDigitChars 10 (fraction k m) 0 * 10 ^ (k - (fraction k m).length) = m := by
  induction k generalizing m with
  | zero => simp [fraction] at h ⊢; omega
  | succ k ih =>
    simp only [fraction]
    split
    · simp_all
    · have hp : 0 < 10 ^ k := Nat.pow_pos (by decide)
      have hd : m / 10 ^ k < 10 := by
        rw [Nat.div_lt_iff_lt_mul hp]; simpa [Nat.pow_succ, Nat.mul_comm] using h
      obtain ⟨hlen, hdigits, hvalue⟩ := ih (m % 10 ^ k) (Nat.mod_lt _ hp)
      refine ⟨by simp; omega, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simpa using hd
        · exact hdigits c hc
      · rw [Nat.ofDigitChars_cons_digitChar_of_lt_ten hd, Nat.ofDigitChars_eq_ofDigitChars_zero]
        simp only [List.length_cons, Nat.add_sub_add_right, Nat.mul_zero, Nat.zero_add, Nat.add_mul]
        rw [hvalue, Nat.mul_right_comm, ← Nat.pow_add, Nat.add_sub_cancel' hlen, Nat.mul_comm]
        exact Nat.div_add_mod' m (10 ^ k) |> (Nat.mul_comm _ _ ▸ ·)

theorem takeWhile_digits {a b : List Char} (ha : ∀ c ∈ a, c.isDigit) :
    (a ++ '.' :: b).takeWhile Char.isDigit = a ∧ (a ++ '.' :: b).dropWhile Char.isDigit = '.' :: b := by
  induction a with
  | nil => exact ⟨rfl, rfl⟩
  | cons c a ih => simp_all [List.takeWhile, List.dropWhile]

theorem all_digits {a : List Char} (ha : ∀ c ∈ a, c.isDigit) :
    a.takeWhile Char.isDigit = a ∧ a.dropWhile Char.isDigit = [] := by
  induction a with
  | nil => exact ⟨rfl, rfl⟩
  | cons c a ih => simp_all [List.takeWhile, List.dropWhile]

/-- **Показано ровно то, что посчитано.** Если прочитать напечатанный ответ, получится то же число. -/
theorem render_reads_back (n : Nat) : number (render n) = some ((n : Rat) / 10000) := by
  have hw : ∀ c ∈ Nat.toDigits 10 (n / 10000), c.isDigit := fun c hc =>
    Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  obtain ⟨hlen, hdigits, hvalue⟩ := fraction_value 4 (n % 10000) (Nat.mod_lt _ (by decide))
  have hn := Nat.div_add_mod n 10000
  have hneg : ¬ ((n : Int) < 0) := by omega
  simp only [render, Int.natAbs_natCast, hneg, ↓reduceIte, List.nil_append]
  split
  · rename_i hempty
    have hm : n % 10000 = 0 := by simpa [hempty] using hvalue.symm
    have hz : n = 10000 * (n / 10000) := by omega
    simp only [number, List.append_nil, all_digits hw, Nat.toDigits_ne_nil, ↓reduceIte,
      Nat.ofDigitChars_ten_toDigits, Option.some.injEq]
    have : (n : Rat) = 10000 * ((n / 10000 : Nat) : Rat) := by exact_mod_cast hz
    grind
  · rename_i hpart
    have hall : (fraction 4 (n % 10000)).all Char.isDigit = true := by simpa using hdigits
    simp only [number, takeWhile_digits hw, hall, true_and, ne_eq, List.append_eq_nil_iff,
      Nat.toDigits_ne_nil, false_and, not_false_eq_true, ↓reduceIte, Option.some.injEq,
      Nat.ofDigitChars_append, Nat.ofDigitChars_ten_toDigits, Rat.mkRat_eq_div]
    rw [Nat.ofDigitChars_eq_ofDigitChars_zero]
    generalize (fraction 4 (n % 10000)).length = len at *
    generalize Nat.ofDigitChars 10 (fraction 4 (n % 10000)) 0 = f at *
    generalize n / 10000 = w at *
    have total : (n : Rat) = 10000 * (w : Rat) + (f : Rat) * ((10 ^ (4 - len) : Nat) : Rat) := by
      rw [← hvalue] at hn; exact_mod_cast hn.symm
    have : len = 0 ∨ len = 1 ∨ len = 2 ∨ len = 3 ∨ len = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Int.natCast_add, Int.natCast_mul, Rat.intCast_add, Rat.intCast_mul,
        Rat.intCast_natCast] <;> grind

/-- Число со знаком. -/
def signed (text : List Char) : Option Rat :=
  match text with
  | '-' :: rest => (number rest).map (- ·)
  | _ => number text

/-- **И для отрицательных ответов тоже.** -/
theorem every_answer_reads_back (n : Int) : signed (render n) = some ((n : Rat) / 10000) := by
  by_cases h : n < 0
  · obtain ⟨m, rfl⟩ : ∃ m : Nat, n = -(m : Int) := ⟨n.natAbs, by omega⟩
    have hm : render (-(m : Int)) = '-' :: render (m : Int) := by
      have : ¬ ((m : Int) < 0) := by omega
      simp only [render, h, this, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast, List.cons_append,
        List.nil_append]
    rw [hm, signed, render_reads_back, Option.map_some, Rat.intCast_neg, Rat.intCast_natCast]
    congr 1
    grind
  · obtain ⟨m, rfl⟩ : ∃ m : Nat, n = (m : Int) := ⟨n.natAbs, by omega⟩
    have back := render_reads_back m
    rw [Rat.intCast_natCast]
    unfold signed
    split
    · rename_i rest hr
      rw [hr] at back
      have : ('-').isDigit = false := by decide
      simp [number, List.dropWhile, this] at back
    · exact back

/-- Точное значение примера. -/
def value (text : String) : Option Rat := do
  (← parse (← tokens text.toList)).eval

def answer (text : String) : String :=
  match tokens text.toList >>= parse with
  | none => "не понял пример, можно числа, +, -, *, / и скобки"
  | some e =>
    match e.eval with
    | none => "деление на ноль"
    | some value => String.ofList (render (units value))

end LaundryBot.Calc
