import Capas

/-! El cargo del y que precede a z también está limitado por la razón y/z.
    Se usa el máximo déficit de cada camino, sin independencia condicional. -/
namespace Capas
open Finset CollatzLocal.Descent CollatzLocal.Descent.Record
open CollatzLocal.Rival CollatzLocal.Slide

variable {j y z L b : ℕ}

/-- Si hay impares y el déficit es al menos 27L−2,
    incluso tras descontar L bits la ganancia queda por debajo de 0,999. -/
theorem razon (hp : 0 < oddCount y j)
    (hd : 43 * oddCount y j + 27 * L ≤ 27 * j + 2) :
    gain y j * 2^L ≤ 0.999 := by
  have hi : L ≤ j := by omega
  have h : 27 * oddCount y j ≤ 17 * (j-L) := by
    by_cases he : 4 ≤ oddCount y j
    · omega
    rcases (show oddCount y j = 1 ∨ oddCount y j = 2 ∨ oddCount y j = 3 by omega) with e|e|e <;> omega
  have gv : gain y j * 2^L = (3 : ℝ)^oddCount y j / 2^(j-L) := by
    rw [gain, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity),
      mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
  rw [gv]
  apply le_of_pow_le_pow_left₀ (n:=17) (by decide) (by norm_num)
  calc
    _ = (3 : ℝ)^(17 * oddCount y j) / 2^(17 * (j-L)) := by
      rw [div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm _ 17, Nat.mul_comm _ 17]
    _ ≤ (3^17 / 2^27 : ℝ)^oddCount y j := by
      rw [div_pow, ← pow_mul, ← pow_mul]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_right₀ (by norm_num) h
    _ ≤ (3^17 / 2^27 : ℝ)^1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hp
    _ ≤ _ := by norm_num

theorem altura (hz : 2^16 ≤ z) (hy : y < 2^L*z)
    (hj : Low 27 43 y j) (he : advance y j = z) :
    Cerca (27*L-2) y j := by
  unfold Cerca
  by_contra! hn
  rcases Nat.eq_zero_or_pos (oddCount y j) with h|h
  · have hi : L ≤ j := by omega
    have hu := advance_upper y j
    rw [he,h,pow_zero,one_mul,Nat.mul_add,Nat.mul_one] at hu
    have hh := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
    omega
  · have hr := razon (L:=L) h (by omega)
    have hi := hj.offset (by decide) (by decide)
    rw [he] at hi
    have hu : (y : ℝ) ≤ 2^L * (z : ℝ) := by exact_mod_cast hy.le
    have hm := mul_le_mul_of_nonneg_left hu (gain_pos y j).le
    have hl : (65536 : ℝ) ≤ z := by exact_mod_cast hz
    linarith only [hi,hm,mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg z),hl]

theorem limite (hs : Steep 27 43 z) (hz : 2^16 ≤ z)
    (hc : y ∈ previos b z) (hy : y < 2^L*z) (n : ℕ) :
    Affine.Clear (min b (27*L-2)) n y := by
  obtain ⟨_,_,j,hj,he,hd⟩ := testigo hc
  refine futuro hj he ?_ hs n
  rcases le_total b (27*L-2) with h|h
  · rwa [min_eq_left h]
  · rw [min_eq_right h]
    exact altura hz hy hj he

#print axioms razon
#print axioms altura
#print axioms limite
end Capas
