import PrecioVisitante

namespace PrecioVisitante
open Winding Winding.Shift Winding.History Winding.History.OpenPath
open Winding.History.OpenPath.FiniteWindow Winding.SlopeProducts.Deadline
open Winding.SlopeOrigin Real Finset
noncomputable section

variable {x y l j : ℕ}

/-- No hay condición sobre el cociente de las dos fechas. -/
theorem tension (hs : SmallDescent 48) (ha : ByTime 2048)
    (ho : x%2 = 1) (hf : High x)
    (he : shortcut^[l] y = shortcut^[j] x) (hy : x ≤ y) :
    ell * ((Q : ℝ)*((j:ℝ)-l) - (P : ℝ)*((oddCount x j : ℝ)-oddCount y l))
      < ell + eta*((oddCount y l : ℝ)+600118) := by
  have hx : 0 < x := by omega
  have hp : 0 < y := by omega
  have h₁ : C x j < ell + 600118 * eta := by
    by_cases hj : 0 < j
    · exact precio hs ha ho hf hj
    · have hz : j = 0 := by omega
      rw [hz]
      simp only [C,range_zero,sum_empty,oddCount_zero,Nat.cast_zero,mul_zero,sub_zero]
      linarith only [ell_pos,eta_pos]
  have h₂ := menos y l
  have h₃ : log x ≤ log y :=
    log_le_log (by exact_mod_cast hx) (by exact_mod_cast hy)
  rw [cost_log hx] at h₁
  rw [cost_log hp, he] at h₂
  linarith only [h₁,h₂,h₃]

theorem tope (hs : SmallDescent 48) (ha : ByTime 2048)
    (ho : x%2 = 1) (hf : High x)
    (he : shortcut^[l] y = shortcut^[j] x) (hy : x ≤ y)
    (hp : oddCount y l ≤ 519686666000000) :
    (431166034846567:ℤ)*(j-l:ℤ) -
      683381996816440*((oddCount x j:ℤ)-oddCount y l) ≤ 1 := by
  have t := tension hs ha ho hf he hy
  have hw : (oddCount y l : ℝ) ≤ 519686666000000 := by exact_mod_cast hp
  have b := mul_le_mul_of_nonneg_left hw eta_pos.le
  have aux : (Q : ℝ)*((j:ℝ)-l) - (P : ℝ)*((oddCount x j : ℝ)-oddCount y l) < 2 := by
    apply lt_of_mul_lt_mul_left _ ell_pos.le
    linarith only [t,b,holgura]
  have c : (Q : ℤ)*(j-l:ℤ) - P*((oddCount x j:ℤ)-oddCount y l) < 2 := by
    exact_mod_cast aux
  norm_num [P,Q] at c
  omega

/-- El mínimo entre los enteros que llegan a un punto del camino.
No se exige una elección fija de relojes para los visitantes. -/
def Minimo (x : ℕ) : Prop :=
  1 < x ∧ ∀ j l y : ℕ, 0 < y → shortcut^[l] y = shortcut^[j] x → x ≤ y

theorem piso (hs : SmallDescent 48) (hm : Minimo x) :
    x%2 = 1 ∧ High x := by
  have ht (j : ℕ) : x ≤ shortcut^[j] x :=
    hm.2 j 0 _ (positive_iterates (by have := hm.1; omega) j) rfl
  have ho : x%2 = 1 := by
    have t := ht 1
    have := hm.1
    rw [Function.iterate_one,shortcut] at t
    split at t <;> omega
  have h : 2^48 ≤ x := by
    by_contra! h
    obtain ⟨j,hj⟩ := hs x hm.1 h ho
    exact hj.not_ge (ht j)
  exact ⟨ho, fun j => h.trans (ht j)⟩

end
end PrecioVisitante

#print axioms PrecioVisitante.tension
#print axioms PrecioVisitante.tope
#print axioms PrecioVisitante.piso
