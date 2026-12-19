import CualquierModulo

/-!
  Una única fecha para todas las progresiones del mismo paso. El
  comienzo puede ser mayor que el paso. Se explicita el presupuesto.
-/
namespace Destino
open Finset CollatzLocal Narrow Compact Fold Fold.Header FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
variable {x y z u v a b c d i j k m t s r D R P B N M : ℕ}
variable {L Q e h : ℕ}
open Salidas Reinicios Longitud Raices Five

theorem comun (hM : 0<M) : ∃ j<M, ∀ r<2^(7*M^2),
    Cabe M r (12*M^2+j) (12*M^2) := by
  obtain ⟨j,a,m,hm,h2,h3,he,hs,hj⟩ := factorizar hM
  obtain ⟨R,hr,hr',ha⟩ := construir hm h2 h3 hs
  have hh : M≤M^2 := by rw [pow_two];exact Nat.le_mul_of_pos_left M hM
  refine ⟨j,hj,?_⟩
  intro r h
  have hb : r<2^(12*M^2-2*R-j) := h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hv := mixto (r:=r) ha h3 hm hr (by omega) hb
  rwa [←he] at hv

theorem reducido (hM : 0<M) (hr : r<M) :
    ∃ d, 12*M^2≤d ∧ d<12*M^2+M ∧ Cabe M r d (12*M^2) := by
  obtain ⟨j,hj,h⟩ := comun hM
  have hb : M≤M^2 := by rw [pow_two];exact Nat.le_mul_of_pos_left M hM
  exact ⟨_,Nat.le_add_right _ j,by show 12*M^2+j<_;omega,h r
    ((lt_of_lt_of_le hr (show M≤7*M^2 by omega)).trans Nat.lt_two_pow_self)⟩

theorem general (hM : 0<M) (hr : r<2^(7*M^2)) (hk : 9≤k)
    (hL : ∀ X≥512, X≤2^k*#(clockBand X)) (N : ℕ) :
    N / 2^(12*M^2+k) ≤ cantidadAP Banda.Cumple N M r := by
  obtain ⟨_,_,h⟩ := comun hM
  exact todoN (h r hr) hk hL N

#print axioms comun
#print axioms reducido
#print axioms general
end
end Destino
