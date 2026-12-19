import BandasFinas
import Level.Descent.Thresholds.JointBand

/-!
  Modificación de Thresholds.JointBand, Copyright 2026 Rahil Banthia,
  Apache 2.0. Se conservan las seis bandas ortogonales y sus potencias.
  El coste desplazado requiere un nuevo control de la dispersión.
-/
namespace Capas.Energia
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Five CollatzLocal.Five.LateBands
open CollatzPosDens hiding level
open CollatzPosDens.Level.FixedTime CollatzLocal.Descent.Record.Combined

def indice (t i : ℕ) := 61875+t+5000*i
noncomputable def cuota (t i : ℕ) := 1/(indice t i : ℝ)^2

theorem anterior (t i : ℕ) :
    1/(level t (i+1) : ℝ)^2 ≤ cuota t i := by
  apply div_le_div_of_nonneg_left (by norm_num) (by unfold indice; positivity)
  exact pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (by unfold level indice; omega)) 2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem comun (t i : ℕ) (h : i<6) :
    BandBound (level t i) (level t (i+1)) (bits (4*level t 6) (4*level t 6))
      ((30100*cuota t i)^2) (6*cuota t i) := by
  let n := level t (i+1)
  let m := level t i
  have hn : 92000 ≤ n := by unfold n level; omega
  have hm : m<n := by unfold n m level; omega
  have hw : n ≤ m+5000 := by clear hm hn; unfold n m level; omega
  have hD : 4*n ≤ 4*level t 6 := by clear hw hm hn; unfold n level; omega
  have hd : ∀ d ∈ counts n, d+1158 ≤ m+1 := by
    intro d hg
    have := cut_gap hn hw hg
    omega
  have hh := (headLen_le (n := n) (by omega)).trans hD
  have he := (groupMass_extend_energy hm (by omega : n ≤ 4*level t 6) (kept_subset n)
    (kept_count n) hd hh le_rfl).trans (energia hn hw)
  refine (band_of_head hm.le (kept_subset n) hh le_rfl (cut_loss hn) he).mono ?_ ?_
  · have a : (n:ℝ)-30125 = indice t i := by
      rw [sub_eq_iff_eq_add]
      exact_mod_cast (show n=indice t i+30125 by unfold n indice level; omega)
    rw [a,cuota,←mul_div_assoc,mul_one]
  · have := anterior t i
    unfold n
    rw [←mul_one_div (3:ℝ)]
    linarith only [this]

theorem juntas (t k : ℕ) (hk : k≤6) :
    BandBound (level t 0) (level t k) (bits (4*level t 6) (4*level t 6))
      (∑ i ∈ range k, (30100*cuota t i)^2) (∑ i ∈ range k, 6*cuota t i) := by
  induction k with
  | zero => simpa using BandBound.empty (level t 0) (bits (4*level t 6) (4*level t 6))
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ]
    exact BandBound.join (by unfold level; omega) (by unfold level; omega)
      (ih (by omega)) (comun _ _ hk)

theorem decrece (t : ℕ) : Antitone (cuota t) := by
  intro i j h
  exact div_le_div_of_nonneg_left (by norm_num) (by unfold indice; positivity)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by unfold indice; omega)) 2)

theorem tramo (t i : ℕ) (hi : i ∈ range 6) : 0.5 * cuota t 0 ≤ cuota t i := by
  have hh := mem_range.mp hi
  have h : (indice t i:ℝ) ≤ 1.41*indice t 0 := by
    have he : 100*(indice t i:ℝ) ≤ 141*indice t 0 := by
      exact_mod_cast (show 100*indice t i ≤ 141*indice t 0 by unfold indice; omega)
    linarith
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  unfold cuota
  rw [←mul_div_assoc,div_le_div_iff₀ (by unfold indice; positivity) (by unfold indice; positivity)]
  linarith only [hs,sq_nonneg (indice t 0 : ℝ)]

theorem seis (t : ℕ) :
    (∑ i ∈ range 6, (30100*cuota t i)^2) ≤ (13034*∑ i ∈ range 6, cuota t i)^2 := by
  let u := cuota t 0
  let s := ∑ i ∈ range 6, cuota t i
  have h : ∀ i ∈ range 6, cuota t i^2 + 0.5*u^2 ≤ 1.5*u*cuota t i := by
    intro i hi
    have hg : 0 ≤ (cuota t i - 0.5*u) * (u-cuota t i) :=
      mul_nonneg (sub_nonneg.mpr (tramo t i hi))
        (sub_nonneg.mpr (decrece t (Nat.zero_le i)))
    linarith only [hg]
  have hh := sum_le_sum h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,←mul_sum] at hh
  simp only [Nat.cast_ofNat] at hh
  have hv : (∑ i ∈ range 6, cuota t i ^ 2) + 6*(0.5*u^2) ≤ 1.5*u*s := hh
  simp_rw [mul_pow]
  rw [← mul_sum]
  change _ ≤ 13034^2*s^2
  linarith only [hv,sq_nonneg (4*u-s),sq_nonneg s]

theorem distancia (t : ℕ) :
    Descent.dist (show level t 0 ≤ level t 6 by unfold level; omega) ≤
      13062 * ∑ i ∈ range 6, cuota t i := by
  have hp : 0 < ∑ i ∈ range 6, cuota t i :=
    sum_pos (fun i _ => by unfold cuota indice; positivity) (by simp)
  have h := mean_band (mul_pos (by norm_num : (0:ℝ)<13034) hp)
    ((juntas t 6 le_rfl).mono (seis t) le_rfl)
  rw [←mul_sum] at h
  have hs : ∑ _i ∈ range 6, cuota t 5 ≤ ∑ i ∈ range 6, cuota t i := by
    refine sum_le_sum fun i hi => decrece t ?_
    have := mem_range.mp hi
    omega
  rw [sum_const,nsmul_eq_mul,card_range] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have hv : 128/(level t 6:ℝ)^2 ≤ 128*cuota t 5 := by
    simpa only [←mul_div_assoc,mul_one] using
      mul_le_mul_of_nonneg_left (anterior t 5) (by norm_num : (0:ℝ) ≤ 128)
  apply (Descent.dist_triangle _ (by unfold level; omega)).trans
  linarith only [hp,h,hs,hv]

#print axioms juntas
#print axioms seis
#print axioms distancia
end Capas.Energia
