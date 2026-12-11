import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace RelojesCigarras

/-- Discrete summation by parts; S is the running signed total. -/
theorem partes (n : ℕ) (S x : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, (S (i+1)-S i)*x i =
      S n*x n - S 0*x 0 - ∑ i ∈ Finset.range n, S (i+1)*(x (i+1)-x i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

theorem telescopio (n : ℕ) (x : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, (x (i+1)-x i) = x n - x 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem saldo_creciente (n : ℕ) (S x : ℕ → ℝ) (M : ℝ) (h0 : S 0 = 0)
    (hM : ∀ i ∈ Finset.range n, S (i+1) ≤ M)
    (hx : ∀ i ∈ Finset.range n, x i ≤ x (i+1)) :
    M*x 0-(M-S n)*x n ≤ ∑ i ∈ Finset.range n, (S (i+1)-S i)*x i := by
  have h := Finset.sum_le_sum (s := Finset.range n)
    (f := fun i => S (i+1)*(x (i+1)-x i))
    (g := fun i => M*(x (i+1)-x i))
    (fun i hi => mul_le_mul_of_nonneg_right (hM i hi) (sub_nonneg.mpr (hx i hi)))
  rw [← Finset.mul_sum, telescopio] at h
  rw [partes, h0, zero_mul, sub_zero]
  linarith

theorem presupuesto_costa (v g : ℝ) (hv : v ≤ 196) (hg : g ≤ 32) :
    (25/9)*(v+19*g)+g ≤ 2300 := by linarith

theorem binomial_base : 100 * (100891344545564193334812497256 : ℕ)^2 * 100^2 > 79^2 * 2^200 := by
  norm_num

theorem coeficiente_local :
    (79/100 : ℚ)*(99/100)*(1-400/32400) > 3/4 := by norm_num

theorem tiempo_medio (a c : ℝ) (ha : 87/1000 < a) (hc : c < 301/1000000) :
    1/17000 < (3/4)*a/180-c := by linarith

theorem tiempo_grande (a b c : ℝ) (ha : 87/1000 < a) (hb : b < 14/1000)
    (hc : c < 301/1000000) :
    1/1000 < (3/4)*a-(101/100)*((17/4)*b+2300*c/180) := by linarith

theorem razon_plazos (t : ℝ) (ht : 32400 ≤ t) :
    0 < t-300 ∧ t ≤ (101/100)*(t-300) := by constructor <;> linarith

end RelojesCigarras

#print axioms RelojesCigarras.partes
#print axioms RelojesCigarras.telescopio
#print axioms RelojesCigarras.saldo_creciente
#print axioms RelojesCigarras.presupuesto_costa
#print axioms RelojesCigarras.binomial_base
#print axioms RelojesCigarras.coeficiente_local
#print axioms RelojesCigarras.tiempo_medio
#print axioms RelojesCigarras.tiempo_grande
#print axioms RelojesCigarras.razon_plazos
