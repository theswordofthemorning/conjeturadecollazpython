import Lector

/-!
  Tras el tiempo crítico se identifica el mínimo con densidad uno.
  El reloj del socio y la profundidad se eligen independientemente.
-/
namespace Lector
open Finset Filter Topology CollatzLocal CollatzLocal.Power
open Raices IgualdadIdentitaria

def Superior (a : ℕ → ℕ) := ∃ ε : ℝ, 0 < ε ∧
  ∀ᶠ x : ℕ in atTop, (1+ε) * Real.log x ≤ speed * a x

theorem crece : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem positiva : 0 < speed := lt_of_lt_of_le (by norm_num) speed_bounds.1

theorem encuentra {a b d : ℕ → ℕ} (ha : Superior a)
    (hb : Tendsto b atTop atTop) (hd : Tendsto d atTop atTop) :
    Tendsto (proportion fun x => Acierta x (a x) (b x) (d x)) atTop (𝓝 1) := by
  obtain ⟨ε,hε,he⟩ := ha
  refine by_landing ?_
  filter_upwards [radius_small (half_pos hε)] with j hj
  let N : ℕ := 2^(312*j)
  obtain ⟨L,hL⟩ := margen N
  have alto := crece.eventually (eventually_ge_atTop (speed*L/(ε/2)))
  filter_upwards [hj,he,hb.eventually (eventually_ge_atTop L),
    hd.eventually (eventually_ge_atTop N),alto,eventually_gt_atTop (0:ℕ)] with x hr he hb hd hq hx
  rintro ⟨t,ht,ht',_⟩
  refine hL x _ _ _ t hx hd hb ?_ ht
  have u : speed*L ≤ Real.log x*(ε/2) := (div_le_iff₀ (half_pos hε)).mp hq
  have w : speed*t - Real.log x ≤ ε/2 * Real.log x := (abs_le.mp ht').2.trans hr
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_of_mul_le_mul_left _ positiva
  rw [Nat.cast_add,mul_add]
  linarith only [u,w,he]

#print axioms encuentra
end Lector
