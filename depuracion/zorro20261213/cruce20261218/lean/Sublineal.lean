import RigidezC

/-! Un mismo margen para todas las pendientes y traslaciones fijas. -/
namespace RelojesLibres
open Finset CollatzLocal CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power
open scoped Classical
variable {a b c d x y u i j : ℕ} {M z P Q : ℝ}
variable {E : ℝ}
open Filter Topology Auditoria Ritmo
variable {P Q : ℕ → Prop} {ε : ℝ}

theorem crece : Tendsto rango atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (2^k)] with n h
  exact (Nat.log_pow (by decide : 1 < (2:ℕ)) k).symm.le.trans (Nat.log_mono_right h)

theorem pequeno : Tendsto (fun n => ((rango n:ℝ)+1)/n) atTop (𝓝 0) := by
  have f : Tendsto (fun k : ℕ => ((k:ℝ)+1) / 2^k) atTop (𝓝 0) := by
    have a := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1:ℝ) < 2 by norm_num)
    have b := tendsto_pow_const_div_const_pow_of_one_lt 0 (show (1:ℝ) < 2 by norm_num)
    simpa [div_eq_mul_inv,add_mul] using a.add b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (f.comp crece)
  · exact Eventually.of_forall fun n => by positivity
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n h
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.pow_log_le_self 2 h.ne')

theorem raiz : Tendsto (fun n => radio (rango n) n / n) atTop (𝓝 0) := by
  have hs := (Real.continuous_sqrt.tendsto 0).comp pequeno
  rw [Real.sqrt_zero] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n h
  dsimp only [Function.comp_apply,radio]
  rw [show ((rango n:ℝ)+1)/n = (((rango n:ℝ)+1)*n)/(n:ℝ)^2 by field_simp,
    Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]

theorem sublineal : Tendsto (fun n => margen n / n) atTop (𝓝 0) := by
  have h := (raiz.const_mul 400).add (pequeno.const_mul 4000000000)
  simp only [mul_zero,add_zero] at h
  exact h.congr (fun n => by unfold margen limite; ring)

noncomputable def holgura (u : ℕ) := margen (2*rango u+2)

theorem superior (hu : 0<u) : (rango u:ℝ) * Real.log 2 ≤ Real.log u := by
  have h : (2:ℝ)^rango u ≤ u := by exact_mod_cast Nat.pow_log_le_self 2 hu.ne'
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) h

theorem crece_doble : Tendsto (fun u => 2*rango u+2) atTop atTop :=
  tendsto_atTop_mono (fun u => show rango u ≤ 2*rango u+2 by omega) crece

theorem encaja (he : 0<ε) :
    ∀ᶠ u : ℕ in atTop, 55*holgura u ≤ ε*Real.log u := by
  have hr := (sublineal.comp crece_doble).eventually (gt_mem_nhds
    (show (0:ℝ)<ε/450 by positivity))
  filter_upwards [hr,eventually_gt_atTop (0:ℕ),crece.eventually (eventually_ge_atTop 2)]
    with u h hu hr
  have hh : (2:ℝ) ≤ rango u := by exact_mod_cast hr
  change holgura u / ((2*rango u+2:ℕ):ℝ) < ε/450 at h
  rw [div_lt_iff₀ (by positivity)] at h
  push_cast at h
  have hl := mul_le_mul_of_nonneg_left (show (0.5:ℝ) ≤ Real.log 2 by
    linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) (rango u))
  linarith only [mul_le_mul_of_nonneg_left (hl.trans (superior hu)) he.le,
    mul_le_mul_of_nonneg_left hh he.le,he,h]

theorem sobra (n : ℕ) :
    ∀ᶠ u : ℕ in atTop, (n:ℝ) ≤ holgura u := by
  filter_upwards [(crece.comp crece_doble).eventually (eventually_ge_atTop n)] with u hu
  have hn : (n:ℝ) ≤ rango (2*rango u+2) := by exact_mod_cast hu
  unfold holgura margen limite
  linarith only [hn,radio_pos (rango (2*rango u+2)) (2*rango u+2),Nat.cast_nonneg (α:=ℝ) n]

theorem reserva_fija (ha : 0<a) (b : ℕ) :
    ∀ᶠ u : ℕ in atTop, Bueno (a*u+b) → Reserva (holgura u) a b u (a*u+b) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop (a+b),sobra (a+b+10)]
    with u hu h1 he
  intro hf
  refine reserva_inicial hu ha rfl hf ?_ (by push_cast at he; exact he)
  have hl : rango (a*u+b) ≤ 2*rango u+2 := by
    refine (Nat.log_lt_of_lt_pow (by positivity) (b:=2) ?_).le
    rw [show 2*rango u+2=rango u+1+(rango u+1) by omega,pow_add]
    have ht : u < 2^(rango u+1) := Nat.lt_pow_succ_log_self (by decide) u
    have hh : a*u+b ≤ (a+b)*u := by
      rw [add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hu) _
    exact hh.trans_lt (Nat.mul_lt_mul_of_lt_of_lt (h1.trans_lt ht) ht)
  exact mul_le_mul_of_nonneg_left (limite_mono (Nat.log_mono_right hl) hl) (by norm_num)

#print axioms pequeno
#print axioms raiz
#print axioms sublineal
#print axioms encaja
#print axioms sobra
#print axioms reserva_fija
end RelojesLibres
