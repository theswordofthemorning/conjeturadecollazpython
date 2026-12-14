/- El techo de los retardos se calcula de nuevo en cada prefijo.
   La posición se mide siempre desde el origen de la lectura. -/
import CrecimientoRelativo
namespace Camaleonas.Repeticiones
open Salidas Subespacios Intervalos Huecos Finset
variable {b x n K r C t : ℕ} {ε : ℝ} {c : ℕ → ℕ}

def Local (x n b K : ℕ) (c : ℕ → ℕ) :=
  ∀ i<n, K*c i≤b+i ∧ (c i≠0 → ¬Malo x (c i) i)

theorem cola (ha : Local x n b K c) (ht : t≤n) :
    Local (iterar t x) (n-t) (b+t) K (Huecos.trasladar c t) := by
  intro i hi
  obtain ⟨hu,hv⟩ := ha (t+i) (by omega)
  refine ⟨by unfold Huecos.trasladar; omega,fun he => ?_⟩
  unfold Malo Distinta at *
  unfold Huecos.trasladar at *
  rw [←sumar t (c (t+i)),add_comm t (c (t+i)),sumar (c (t+i)) t,
    ←sumar t i,←sumar t i]
  exact hv he

theorem coste_prefijo (hf : PorBloque r C ε) (hk : 0<K)
    (he : 0<ε) (he' : ε≤1) (hc : (C:ℝ)≤ε*K)
    (hx : 0<x) (hb : x<2^b) (ha : Local x n b K c)
    (ht : t≤n) (hs : cortes t c≤r) :
    (∑ i ∈ range t, (pago x c i-2*ε)/2)≤(b:ℝ) := by
  let H := (b+t)/K
  by_cases hh : 0<H
  · have hu : Admisible x t H c := by
      intro i hi
      obtain ⟨h1,h2⟩ := ha i (by omega)
      exact ⟨(Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; omega),h2⟩
    have hv := hf hx hb hh hu hs
    have hw : (K:ℝ)*H≤(b:ℝ)+t := by exact_mod_cast Nat.mul_div_le (b+t) K
    have hd : (C:ℝ)*H≤ε*(b+t) := by
      refine (mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ)≤H)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hw he.le
    simp_rw [div_eq_mul_inv]
    rw [←sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    nlinarith [mul_le_of_le_one_left (by positivity : (0:ℝ)≤b) he']
  · refine le_trans (sum_nonpos ?_) (by positivity)
    intro i hi
    have hit := mem_range.mp hi
    have hi' := (ha i (by omega)).1
    have hu : c i≤H := (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; omega)
    rw [pago,if_pos (show c i=0 by omega)]
    have hv := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr beta_pos.le)
      (show (0:ℝ)≤((iterar i x%2:ℕ):ℝ) by positivity)
    linarith

#print axioms cola
#print axioms coste_prefijo
end Camaleonas.Repeticiones
