/-! Какой кусок страницы вырезать и до какого размера увеличить. -/

namespace LaundryBot.Crop

/-- Больше Claude всё равно уменьшает. -/
def side : Nat := 1568
def maxZoom : Nat := 3

/-- Отрезок от `a` до `b` процентов стороны длиной `size` пикселей, с округлением наружу. -/
def span (size : Nat) (a b : Rat) : Nat × Nat :=
  ((a * size / 100).floor.toNat, (b * size / 100).ceil.toNat)

/-- Размер стороны `x` после увеличения, `m` — большая сторона. -/
def scale (m x : Nat) : Nat :=
  if maxZoom * m ≤ side then maxZoom * x else max 1 ((x * side + m / 2) / m)

/-- **Вырезанный кусок не пустой и не выходит за край страницы.** -/
theorem span_inside (size : Nat) (a b : Rat) (hs : 0 < size) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 100) : (span size a b).1 < (span size a b).2 ∧ (span size a b).2 ≤ size := by
  have hsq : (0 : Rat) < size := by exact_mod_cast hs
  have lt : a * size / 100 < b * size / 100 := by
    have := Rat.mul_lt_mul_of_pos_right hab hsq
    grind
  have nonneg : 0 ≤ a * size / 100 := by
    have := Rat.mul_nonneg ha (Rat.le_of_lt hsq)
    grind
  have top : b * size / 100 ≤ ((size : Int) : Rat) := by
    have := Rat.mul_le_mul_of_nonneg_right hb (Rat.le_of_lt hsq)
    have cast : ((size : Int) : Rat) = (size : Rat) := Rat.intCast_natCast size
    grind
  have h0 : (0 : Int) ≤ (a * size / 100).floor := Rat.le_floor_iff.mpr nonneg
  have h1 : (b * size / 100).ceil ≤ (size : Int) := Rat.ceil_le_iff.mpr top
  have h2 : (a * size / 100).floor < (b * size / 100).ceil := by
    have l := Rat.floor_le (a := a * size / 100)
    have r := Rat.le_ceil (x := b * size / 100)
    have : ((a * size / 100).floor : Rat) < ((b * size / 100).ceil : Rat) := by grind
    exact_mod_cast this
  simp only [span]
  omega

/-- **Картинка не больше, чем нужно Claude, и не пустая.** -/
theorem scale_fits (m x : Nat) (hx : 0 < x) (hm : x ≤ m) : 0 < scale m x ∧ scale m x ≤ side := by
  unfold scale
  split
  · unfold maxZoom side at *; omega
  · have : (x * side + m / 2) / m < side + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have := Nat.mul_le_mul_right side hm
      have : (side + 1) * m = m * side + m := by rw [Nat.add_mul, Nat.mul_comm]; omega
      omega
    unfold side at *; omega

end LaundryBot.Crop
