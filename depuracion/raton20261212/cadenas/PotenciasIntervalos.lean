/- Los exponentes que se necesitan para coeficientes variables se
   eligen en dos cajas sucesivas con pocas clases nuevas. -/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace Camaleonas.Intervalos
open Filter Topology

theorem dos_cajas (m : ℕ) (hm : 0<m) (F : ℕ → ℕ)
    (hf : ∀ l, 1≤l → 1≤F l ∧ F l≤l^m) :
    ∃ l : ℕ, 1≤l ∧ 2048*m*(F (l+1)-F l)≤F l := by
  by_contra! hu
  let d := 2048*m
  have hd : (0:ℝ)<d := by unfold d; positivity
  let c : ℝ := 1+1/d
  have hc : 1<c := by unfold c; exact lt_add_of_pos_right _ (by positivity)
  have hp : 0<c := by linarith
  have crecimiento (l : ℕ) (hl : 1≤l) : c*(F l:ℝ) ≤ F (l+1) := by
    have hh := hu l hl
    have hj : F l≤F (l+1) := by
      by_contra! hr
      rw [Nat.sub_eq_zero_of_le hr.le,mul_zero] at hh
      omega
    have he : F l+d*F l≤d*F (l+1) := by
      have ht := Nat.add_le_add_right hh.le (d*F l)
      change F l+d*F l≤d*(F (l+1)-F l)+d*F l at ht
      rwa [←mul_add,Nat.sub_add_cancel hj] at ht
    have hw : (F l:ℝ)+d*(F l:ℝ)≤d*(F (l+1):ℝ) := by exact_mod_cast he
    unfold c
    rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul,←le_sub_iff_add_le',div_le_iff₀ hd]
    linarith
  have bajo (l : ℕ) (hl : 1≤l) : c^l≤c*(F l:ℝ) := by
    induction l,hl using Nat.le_induction with
    | base =>
      rw [pow_one]
      exact le_mul_of_one_le_right hp.le (by exact_mod_cast (hf 1 le_rfl).1)
    | succ l hl ih =>
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (ih.trans (crecimiento l hl)) hp.le
  have ht := tendsto_pow_const_div_const_pow_of_one_lt m hc
  obtain ⟨l,hl,hl'⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (ht.eventually (gt_mem_nhds (by positivity : (0:ℝ)<1/c)))).exists
  have hv : (l:ℝ)^m/c^l<1/c := hl'
  rw [div_lt_div_iff₀ (by positivity) hp,one_mul,mul_comm] at hv
  have hh : (F l:ℝ)≤(l:ℝ)^m := by exact_mod_cast (hf l hl).2
  exact hv.not_ge ((bajo l hl).trans (mul_le_mul_of_nonneg_left hh hp.le))

#print axioms dos_cajas
end Camaleonas.Intervalos
