import Level.Count.Comparison.CompactJoint
import Level.Count.Lift.LiftReceiver

/-!
  Ratón y Leonas. Se usa el encabezado completo de Banthia para fijar
  cualquier número de trits hasta la precisión sobrante. La diana y el
  resto se eligen antes de construir el antepasado.
-/
namespace Destino
open Finset CollatzLocal Narrow Compact Fold Fold.Header FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option exponentiation.threshold 2048
variable {x y z u v a b c d i j k m t s r D R P B N M : ℕ}

theorem mascara (h : Full D R (P+R)) (hr : 0<R)
    (hx : ¬ 3 ∣ x) (c : ℕ) :
    ∃ w : BWord, w.length=D ∧ ones w=R ∧
      numerator w + 3^R * c ≡ 2^D*x [MOD 3^(P+R)] := by
  let q := (3^P-1)*c
  have hc : q+c=3^P*c := by
    rw [show q+c=((3^P-1)+1)*c by rw [Nat.succ_mul]]
    rw [Nat.sub_add_cancel (by positivity : 0<3^P)]
  have hu : ¬ 3 ∣ 2^D*x+3^R*q := by
    rw [← Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_pow_self 3 hr.ne') q)]
    exact fun ha => (Nat.prime_three.dvd_mul.mp ha).elim
      (fun ht => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow ht)) hx
  obtain ⟨w,hw,ho,hb⟩ := h _ hu
  refine ⟨w,hw,ho,(hb.add_right _).trans ?_⟩
  rw [Nat.add_assoc,←Nat.mul_add,hc,←Nat.mul_assoc,←pow_add,Nat.add_comm R P]
  exact Nat.add_mul_mod_self_left _ _ _

theorem inversa (h : Full D R (P+R)) (hr : 0<R)
    (hx : 0<x) (hu : ¬3 ∣ x) (c : ℕ) :
    ∃ t, t ≡ c [MOD 3^P] ∧ tmap^[D] t=x ∧ Trace x t R D ∧ 3^R*t≤2^D*x := by
  obtain ⟨w,rfl,rfl,hb⟩ := mascara h hr hu c
  exact receiver_of_word w hx hb

theorem libre18 (hx : 0<x) (hu : ¬3 ∣ x) (c : ℕ) :
    ∃ t, t ≡ c [MOD 3^18] ∧ tmap^[935] t=x ∧
      2^917*x≤t ∧ 3^9*t≤2^935*x := by
  obtain ⟨t,ht,he,hp,hb⟩ := inversa (P:=18) full935 (by decide) hx hu c
  exact ⟨t,ht,he,hp.lower (by decide),hb⟩

#print axioms mascara
#print axioms inversa
#print axioms libre18
end
end Destino
