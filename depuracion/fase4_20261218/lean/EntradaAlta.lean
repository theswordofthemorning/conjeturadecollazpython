import FechasDeControl

namespace CotaAbierta
open Winding Winding.Shift Winding.History Winding.History.OpenPath
open Winding.History.OpenPath.FiniteWindow Winding.SlopeProducts.Deadline
open Winding.SlopeOrigin Winding.Slope.Bounded Winding.Slope.Bounded.Eight
open Real Finset
noncomputable section

variable {x y i j n c m s t l : ℕ} {K : ℤ}

/-- Una unidad de la clase está en la parte alta incluso al remontar. -/
theorem altura (hs : SmallDescent 64) (hm : PrecioVisitante.Minimo x) :
    2^64 ≤ x ∧ Tall x := by
  have ho := (PrecioVisitante.piso (of_descent hs).1 hm).1
  have hx : 2^64 ≤ x := by
    by_contra! he
    obtain ⟨j,hj⟩ := hs x hm.1 he ho
    exact hj.not_ge (hm.2 j 0 _ (positive_iterates (by have := hm.1; omega) j) rfl)
  exact ⟨hx,fun i z d hu he => hx.trans (hm.2 i d z (by omega) he)⟩

theorem extra (hx : 2^64 ≤ x) :
    4300088629776831 * g x ≤ 100000000000 * ell := by
  by_cases ho : x%2 = 1
  · have hp : (18446744073709551616:ℝ) ≤ x := by
      exact_mod_cast (show 18446744073709551616 ≤ x by omega)
    have h : 0 < (x:ℝ) := by linarith only [hp]
    have hb : 1/(3*(x:ℝ)) ≤ 1/(3*18446744073709551616) := by
      gcongr
    have hu := log_le_sub_one_of_pos (by positivity : 0 < 1 + 1/(3*(x:ℝ)))
    rw [g,ite_eq_left ho]
    rw [show ell = log 2 / 431166034846567 by norm_num [ell,Q]]
    linarith only [hu,hb,log_intervals.1]
  · rw [g,ite_eq_right ho]
    linarith only [ell_pos]

theorem margen :
    8 * ell < 4300088629776831 * eta ∧
    (4300088629776831 * eta - 8 * ell) * 1000000000000000000 <
      637 * 431166034846567 * ell := by
  norm_num [eta,ell,P,Q]
  constructor <;> linarith only [log_intervals.1,log_intervals.2.1,
    log_intervals.2.2.1,log_intervals.2.2.2]

end
end CotaAbierta

#print axioms CotaAbierta.altura
#print axioms CotaAbierta.extra
#print axioms CotaAbierta.margen
