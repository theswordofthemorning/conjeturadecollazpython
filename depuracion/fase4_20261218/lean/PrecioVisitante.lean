import CycleResult

/-! Se usan los lemas públicos de Banthia de cycles/ en la revisión
d104e8cc9b8bd33614faaa736a50347ec5e76ca7. Los dos cálculos externos
que se necesitan aquí figuran como hipótesis. -/
namespace PrecioVisitante
open Winding Winding.Shift Winding.History Winding.History.OpenPath
open Winding.History.OpenPath.FiniteWindow Winding.SlopeProducts.Deadline
open Winding.SlopeOrigin Real Finset
noncomputable section

variable {x y l j : ℕ}

/-- Incorporar un primer impar, aun si era múltiplo de tres. -/
theorem absorbe (ho : x % 2 = 1) :
    g x + log (1 - 3/(2*(shortcut x:ℝ))) ≤ 0 := by
  have h : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hx : 1 ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have igual : 2 * (shortcut x : ℝ) = 3 * (x : ℝ) + 1 := by
    exact_mod_cast (show 2 * shortcut x = 3*x+1 by rw [shortcut]; split <;> omega)
  have hp : 0 < 1 - 3/(3*(x:ℝ)+1) := by
    rw [sub_pos, div_lt_iff₀ (by positivity : 0 < 3*(x:ℝ)+1)]
    linarith
  rw [g,ite_eq_left ho,igual, ← log_mul (by positivity) hp.ne']
  apply log_nonpos (by positivity)
  have eq : (1 + 1/(3*(x:ℝ))) * (1 - 3/(3*x+1)) = 1-2/(3*x) := by
    field_simp
    ring
  rw [eq]
  exact sub_le_self _ (by positivity)

theorem precio (hs : SmallDescent 48) (ha : ByTime 2048)
    (ho : x % 2 = 1) (hf : High x) (hj : 0 < j) :
    C x j < ell + 600118 * eta := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j from hj)
  have hu : shortcut x % 3 ≠ 0 := by unfold shortcut; split <;> omega
  have hr : High (shortcut x) := high_forward hf 1
  have hm := (mixed_iff _ _ _).mp (mixed_by (weaken ha (by decide : 2048 ≤ 100000)))
  have a := any_prefix hs (Eval.valid Eval.head) hm hu (high_nonsettling hr) i
  have b := potential_upper hu (hr 0)
  have c : C x 1 = g x - eta := by
    have eq : oddCount x 1 = 1 := by rw [oddCount_succ,oddCount_zero]; simpa using ho
    simp [C,eq]
  rw [cost_add,c, Function.iterate_one]
  linarith only [a,b,absorbe ho]

theorem menos (y l : ℕ) : -eta * oddCount y l ≤ C y l := by
  have h : 0 ≤ ∑ t ∈ range l, g (shortcut^[t] y) :=
    sum_nonneg (fun _ _ => g_nonneg _)
  unfold C
  linarith only [h]

theorem holgura : eta * (519686666000000+600118) < ell := by
  norm_num [eta,ell,P,Q]
  linarith only [log_intervals.2.1, log_intervals.2.2.1]

end
end PrecioVisitante

#print axioms PrecioVisitante.absorbe
#print axioms PrecioVisitante.precio
#print axioms PrecioVisitante.menos
#print axioms PrecioVisitante.holgura
