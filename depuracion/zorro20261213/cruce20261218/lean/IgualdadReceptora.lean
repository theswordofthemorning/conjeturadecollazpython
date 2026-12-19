import CabeceraMixta
import Level.Count.Lift.LiftReceiver

/-!
  Para obtener la igualdad exacta a partir de receiver_of_word, se pide
  una precisión que excede las dos cantidades que se comparan.
-/
namespace Destino
open Finset CollatzLocal Narrow Compact Fold Fold.Header FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
variable {x y z u v a b c d i j k m t s r D R P B N M : ℕ}
variable {L Q e h : ℕ}

theorem entera (w : BWord) (hx : 0<x)
    (h : numerator w ≡ 2^w.length*x [MOD 3^ones w]) :
    ∃ z, tmap^[w.length] z=x ∧ Trace x z (ones w) w.length ∧
      numerator w+3^ones w*z=2^w.length*x := by
  let y := 2^w.length*x
  let q := numerator w+y
  have hq : q<3^(q+ones w) :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_pow_self (by decide))
  obtain ⟨a,ha⟩ := resta (by positivity : 0<3^(q+ones w)) (numerator w) y
  have hb : numerator w+a ≡ numerator w [MOD 3^ones w] :=
    (ha.of_dvd (pow_dvd_pow _ (Nat.le_add_left ..))).trans h.symm
  have hd : 3^ones w ∣ a := Nat.modEq_zero_iff_dvd.mp
    (Nat.ModEq.add_left_cancel' (numerator w) (by rwa [add_zero]))
  obtain ⟨t,rfl⟩ := hd
  obtain ⟨z,hz,hm,ht,hu⟩ := receiver_of_word w hx ha
  have hc : 3^ones w*z ≡ 3^ones w*t [MOD 3^(q+ones w)] := by
    rw [Nat.add_comm q,pow_add]
    exact hz.mul_left' _
  refine ⟨z,hm,ht,((hc.add_left _).trans ha).eq_of_lt_of_lt ?_ ?_⟩
  · exact (Nat.add_le_add_left hu _).trans_lt hq
  exact (Nat.le_add_left ..).trans_lt hq

theorem emitir (h : Completa m P D R) (hu : Nat.Coprime 3 m)
    (hm : 0<m) (hr : 0<R) (hx : 0<x) (hx' : ¬3 ∣ x) (c : ℕ) :
    ∃ t, t ≡ c [MOD m*3^P] ∧ tmap^[D] t=x ∧ Trace x t R D ∧ 3^R*t≤2^D*x := by
  obtain ⟨u,hv⟩ := resta (by positivity : 0<m*3^(P+R)) (3^R*c) (2^D*x)
  have hb : 3 ∣ m*3^(P+R) := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have h0 : ¬3 ∣ u := by
    have h3 := (hv.dvd_iff hb)
    have hd := dvd_mul_of_dvd_left (dvd_pow_self 3 hr.ne') c
    intro h1
    exact (Nat.prime_three.dvd_mul.mp (h3.mp (dvd_add hd h1))).elim
      (fun hp => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hp)) hx'
  obtain ⟨w,hw,ho,h1,h2⟩ := h _ h0
  have hc := (Nat.modEq_and_modEq_iff_modEq_mul (hu.symm.pow_right _)).mp ⟨h1,h2⟩
  rw [add_comm (3^R*c) u] at hv
  have hv' := (hc.add_right (3^R*c)).trans hv
  have ht : numerator w ≡ 2^w.length*x [MOD 3^ones w] := by
    rw [hw,ho]
    have hd := dvd_mul_of_dvd_right (pow_dvd_pow 3 (Nat.le_add_left R P)) m
    have ht' := hv'.of_dvd hd
    exact (show numerator w+3^R*c ≡ numerator w [MOD 3^R] from Nat.add_mul_mod_self_left ..).symm.trans ht'
  obtain ⟨t,he,ht,hy⟩ := entera w hx ht
  rw [hw] at he
  rw [hw,ho] at ht hy
  refine ⟨t,?_,he,ht,by omega⟩
  rw [←hy] at hv'
  have hs := Nat.ModEq.add_left_cancel' _ hv'.symm
  rw [Nat.add_comm P R,pow_add,mul_left_comm m] at hs
  exact Nat.ModEq.mul_left_cancel' (by positivity : 3^R≠0) hs

#print axioms entera
#print axioms emitir
end
end Destino
