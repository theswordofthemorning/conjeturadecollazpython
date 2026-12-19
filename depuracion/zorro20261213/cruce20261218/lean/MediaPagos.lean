import FechasDistintas

/-!
  La condición de medias acotadas se puede debilitar en la muestra
  natural hasta crecimiento menor que cualquier constante por bit.
-/
namespace Encuentros
open Finset CollatzLocal CollatzLocal.Ceiling IgualdadIdentitaria Raices
variable {a b c d e i j k m n x y z B D H K M N T : ℕ} {S U : Finset ℕ}
open Filter Topology CollatzPosDens
open Narrow Narrow.TailDensity Gate Passage
open Ratón.Tronco Longitud Power
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1000000
open Auditoria
variable {A R V : ℕ → ℕ}

theorem disponible (D : ℕ) (h : Subpotencia A R) :
    ∀ᶠ N in atTop, techoC D ≤ N ∧ Hasta (freno D) (costeC D) N (A N) (R N) := by
  let L := max 1 (grado (freno D) (costeC D))
  have hL : 0<L := lt_of_lt_of_le (by decide : 0<1) (le_max_left ..)
  filter_upwards [h L hL, (crecen hL).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (techoC D),eventually_gt_atTop 0] with N hs hn hD hp
  refine ⟨hD,hp,hs.1,bits L N,hn,hs.2.1,hs.2.2,?_⟩
  exact (Nat.mul_le_mul_right _ (le_max_right 1 _)).trans (Nat.mul_div_le _ _)

theorem grande (datos : Datos) (hx : Odd x) (h : ¬ Futuro.repite x)
    (hs : Subpotencia A R) (hv : Tendsto V atTop atTop) (C : ℕ) :
    ∀ᶠ N in atTop,C*N<cruce x (V N) (A N) (R N) N := by
  let k := 2*tarifa*C+1
  filter_upwards [disponible (alto x k) hs,hv.eventually (eventually_ge_atTop k),
    eventually_gt_atTop 0] with N hn hk hp
  have ht := movil_distintas datos hx (varias h _) hk hn.1 hn.2
  rw [Nat.mul_comm N] at ht
  have hh := (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (2*tarifa*C)) hp).trans_le ht
  rw [Nat.mul_assoc] at hh
  exact Nat.lt_of_mul_lt_mul_left hh

theorem criterio (datos : Datos) (hx : Odd x)
    (hs : Subpotencia A R) (hv : Tendsto V atTop atTop) :
    Futuro.repite x ↔ ∃ C, ∀ L, ∃ N≥L, cruce x (V N) (A N) (R N) N ≤ C*N := by
  constructor
  · intro h
    obtain ⟨C,hC⟩ := acotado h
    exact ⟨C,fun L => ⟨L,le_rfl,hC _ _ _ _⟩⟩
  rintro ⟨C,hC⟩
  by_contra h
  obtain ⟨L,hL⟩ := eventually_atTop.mp (grande datos hx h hs hv C)
  obtain ⟨N,hn,hv'⟩ := hC L
  exact (hL N hn).not_ge hv'

#print axioms disponible
#print axioms grande
#print axioms criterio

end
end Encuentros
