import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open scoped BigOperators

namespace BrechaCigarras

/-- Replacing two signed units at one state with one at each child. -/
theorem reparto (resto peso fuente g a b : ℝ) (h : 2*g = 2*fuente+a+b) :
    resto + 2*peso*g = resto + 2*peso*fuente + peso*a + peso*b := by
  linear_combination peso * h

/-- Sign-sensitive enclosure of the residual contribution of any finite witness. -/
theorem encerrar {ι : Type*} (soporte : Finset ι) (peso bajo alto g : ι → ℝ)
    (hb : ∀ e ∈ soporte, bajo e ≤ g e) (ha : ∀ e ∈ soporte, g e ≤ alto e) :
    (∑ e ∈ soporte, min (peso e * bajo e) (peso e * alto e)) ≤
      ∑ e ∈ soporte, peso e * g e ∧
    (∑ e ∈ soporte, peso e * g e) ≤
      ∑ e ∈ soporte, max (peso e * bajo e) (peso e * alto e) := by
  constructor <;> apply Finset.sum_le_sum <;> intro e he
  · by_cases hp : 0 ≤ peso e
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hb e he) hp)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (ha e he) (le_of_not_ge hp))
  · by_cases hp : 0 ≤ peso e
    · exact (mul_le_mul_of_nonneg_left (ha e he) hp).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left (hb e he) (le_of_not_ge hp)).trans (le_max_left _ _)

theorem cota_por_periodos (par impar : ℝ) (hp : par < 24)
    (hd : 3/32 < impar-par) : 257 * par < 256 * impar := by linarith

theorem bloques (par impar q largo malosPar malosImpar : ℝ)
    (hl : 0 < largo) (hq : 256 ≤ q) (hd : par < impar)
    (hm : 257*par < 256*impar)
    (hpar : malosPar ≤ (q+1)*largo*par)
    (himpar : q*largo*impar ≤ malosImpar) :
    malosPar < malosImpar := by
  have h₁ : 0 ≤ (q-256)*(impar-par) :=
    mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hd.le)
  have h₂ : (q+1)*par < q*impar := by nlinarith
  have h₃ := mul_lt_mul_of_pos_right h₂ hl
  nlinarith only [hpar, himpar, h₃]

end BrechaCigarras

#print axioms BrechaCigarras.reparto
#print axioms BrechaCigarras.encerrar
#print axioms BrechaCigarras.cota_por_periodos
#print axioms BrechaCigarras.bloques
