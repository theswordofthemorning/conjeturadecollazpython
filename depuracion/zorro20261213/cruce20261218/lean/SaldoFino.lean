import SeisBandas
import Level.Descent.Thresholds.JointLedger

/-!
  Adaptación de Thresholds.JointLedger, Copyright 2026 Rahil Banthia,
  Apache 2.0. Mismos seis intervalos y mismas fronteras exteriores.
  Se usa el coste del par de recuentos y la precisión trasladada. La
  desigualdad final admite cualquier prueba sobre el saldo inicial.
-/
namespace Capas.Energia
open Finset Filter Topology CollatzLocal CollatzLocal.Descent
open CollatzLocal.Descent.Record CollatzLocal.Descent.Record.Combined
variable {F : ℕ → Prop} {A p : ℝ}

private noncomputable def edge (F : ℕ → Prop) (t i : ℕ) : ℝ :=
  full F (level t i) (3 * stretch t) (2 * (3 * stretch t))

private theorem slab_step (hf : Stable F) (t i : ℕ) (hi : i ∈ range 6) :
    ledger F (level 0 i) (t + 1) - ledger F (level 0 i) t ≤
      edge F t (i + 1) - edge F t i + 5000 / (stretch t : ℝ) := by
  have hi' := mem_range.mp hi
  have hu : ∑ j ∈ range 5000, defect F (level t i + j) (stretch t) ≤
      5000 / (stretch t : ℝ) := by
    refine (sum_le_sum (s := range 5000) (g := fun _ => 1 / (stretch t : ℝ)) ?_).trans_eq ?_
    · intro j hj
      have := mem_range.mp hj
      apply defect_bound F (stretch_pos t)
      rw [show level t i + j = (87000 + 5000 * i + j) + t by unfold level; omega]
      exact stretch_dvd (by omega) t
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  unfold ledger edge
  rw [stretch_succ, show level 0 i + (t+1) = level t i + 1 by unfold level; omega,
    show level 0 i + t = level t i by unfold level; omega, slab_balance hf (stretch_big t),
    show level t i + 5000 = level t (i+1) by unfold level; omega,
    show 6 * stretch t = 2 * (3 * stretch t) by omega]
  exact add_le_add le_rfl hu

private theorem total_step (hf : Stable F) (t : ℕ) :
    total F (t + 1) - total F t ≤
      6531 * ∑ i ∈ range 6, cuota t i + 30000 / (stretch t : ℝ) := by
  have hd : 3 ^ level t 6 ∣ 3 * stretch t := by
    rw [show level t 6 = 116999 + t + 1 by unfold level; omega, pow_succ']
    exact Nat.mul_dvd_mul_left _ (stretch_dvd le_rfl t)
  have he : edge F t 6 - edge F t 0 ≤ (13062 * ∑ i ∈ range 6, cuota t i) / 2 :=
    (signed_upper F (by unfold level; omega : level t 0 ≤ level t 6)
      (Nat.mul_pos (by decide) (stretch_pos t)) hd).trans
      (div_le_div_of_nonneg_right (distancia t) (by norm_num))
  have hs := sum_le_sum (slab_step hf t)
  rw [sum_sub_distrib, sum_add_distrib, sum_range_sub, sum_const,
    nsmul_eq_mul, card_range] at hs
  push_cast at hs
  refine (hs.trans (add_le_add he le_rfl)).trans_eq ?_
  ring

private noncomputable def pot (t : ℕ) : ℝ :=
  (∑ i ∈ range 6, 6531 / ((indice t i : ℝ) - 1)) + 45000 / (stretch t : ℝ)

private theorem drop (x : ℝ) (hx : 1 < x) :
    6531 * (1 / x ^ 2) + 6531 / x ≤ 6531 / (x - 1) := by
  have h : 0 < x := by linarith
  have h' : 0 < x - 1 := by linarith
  field_simp
  linarith

private theorem pot_step (t : ℕ) :
    (6531 * ∑ i ∈ range 6, cuota t i + 30000 / (stretch t : ℝ)) + pot (t+1) ≤ pot t := by
  have hu : 6531 * ∑ i ∈ range 6, cuota t i +
      (∑ i ∈ range 6, 6531 / ((indice (t+1) i : ℝ) - 1)) ≤
      ∑ i ∈ range 6, 6531 / ((indice t i : ℝ) - 1) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [show indice (t+1) i = indice t i + 1 by unfold indice; omega,
      Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact drop _ (by exact_mod_cast (show 1 < indice t i by unfold indice; omega))
  have hp : 0 < (stretch t : ℝ) := by exact_mod_cast stretch_pos t
  have hv : 30000 / (stretch t : ℝ) + 45000 / (stretch (t+1) : ℝ) =
      45000 / (stretch t : ℝ) := by
    rw [stretch_succ]
    push_cast
    field_simp
    norm_num
  unfold pot
  linarith only [hu,hv]

set_option exponentiation.threshold 700 in
private theorem pot_start : pot 0 ≤ 0.535 := by
  have hs : 10000000000 ≤ stretch 0 :=
    (show 10000000000 ≤ (2 : ℕ) ^ 40 by decide).trans
      ((Nat.pow_le_pow_right (by decide) (by decide : 40 ≤ 640)).trans (stretch_big 0))
  have he : 45000 / (stretch 0 : ℝ) ≤ 45000 / 10000000000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hs)
  unfold pot
  refine (add_le_add le_rfl he).trans ?_
  norm_num [sum_range_succ, indice]

private theorem pot_nonneg (t : ℕ) : 0 ≤ pot t := by
  refine add_nonneg (sum_nonneg ?_) (by positivity)
  intro i _
  exact div_nonneg (by norm_num) (sub_nonneg.mpr
    (by exact_mod_cast (show 1 ≤ indice t i by unfold indice; omega)))

theorem total_acotado (hf : Stable F) (hb : ∑ k ∈ Ico 87000 117000, net F firstScale k ≤ A) (t : ℕ) :
    total F t ≤ A + 0.535 := by
  have h : total F t + pot t ≤ A + 0.535 := by
    induction t with
    | zero =>
      have he : total F 0 = ∑ k ∈ Ico 87000 117000, net F firstScale k := by
        rw [← ledger_start F]
        norm_num [total, sum_range_succ, level]
      linarith only [he.trans_le hb, pot_start]
    | succ t ih => linarith only [ih,total_step hf t,pot_step t]
  exact (le_add_of_nonneg_right (pot_nonneg t)).trans h

theorem saldo (hf : Stable F) (ht : Tendsto (average F) atTop (𝓝 p))
    (hb : ∑ k ∈ Ico 87000 117000, net F firstScale k ≤ A) : 30000 * kappa * p ≤ A + 0.535 := by
  have hh : Tendsto (total F) atTop (𝓝 (∑ _i ∈ range 6, 5000 * kappa * p)) := by
    apply tendsto_finsetSum (f := fun i => ledger F (level 0 i))
    intro i hi
    have := mem_range.mp hi
    have hs := ledger_approx (m := level 0 i) hf (by unfold level; omega)
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
      hs.add ((ht.comp stretch_top).const_mul (5000 * kappa))
  have h := le_of_tendsto hh (Eventually.of_forall (total_acotado hf hb))
  rw [sum_const, nsmul_eq_mul, card_range] at h
  push_cast at h
  linarith only [h]

#print axioms total_acotado
#print axioms saldo
end Capas.Energia
