import GiroTernario

/-!
  Se corrige la última cifra de un numerador sin perder las anteriores.
  El argumento utiliza divisibilidad en ℕ, incluidos los restos cero.
-/
namespace Destino
open Finset CollatzLocal Narrow Compact Fold Fold.Header FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
variable {x y z u v a b c d i j k m t s r D R P B N M : ℕ}
variable {L Q e h : ℕ}

theorem resta (hm : 0<m) (x y : ℕ) : ∃ z, x+z ≡ y [MOD m] := by
  refine ⟨m*x+y-x,?_⟩
  have he := Nat.le_mul_of_pos_left x hm
  rw [Nat.add_sub_of_le (by omega : x≤m*x+y)]
  exact Nat.ModEq.modulus_mul_add

theorem lineal (hm : 0<m) (ha : Nat.Coprime a m) (b y : ℕ) :
    ∃ z, a*z+b ≡ y [MOD m] := by
  obtain ⟨w,hw⟩ := resta hm b y
  have ht := Nat.totient_pos.mpr hm
  refine ⟨a^(m.totient-1)*w,?_⟩
  rw [add_comm,← mul_assoc,←pow_succ',Nat.sub_add_cancel ht]
  refine Nat.ModEq.trans ?_ hw
  simpa only [one_mul] using (((Nat.ModEq.pow_totient ha).mul_right w).add_left b)

theorem extrae (he : a+3^r*x ≡ y [MOD 3^(r+Q)]) :
    ∃ u, u ≡ x [MOD 3^Q] ∧ a+3^r*u ≡ y [MOD 3^(r+(Q+1))] := by
  obtain ⟨z,hz⟩ := resta (by positivity : 0<3^(r+(Q+1))) a y
  have hv : z ≡ 3^r*x [MOD 3^(r+Q)] :=
    Nat.ModEq.add_left_cancel' _ ((hz.of_dvd (pow_dvd_pow _ (by omega))).trans he.symm)
  rw [pow_add] at hv
  have hd := (hv.dvd_iff (dvd_mul_right ..)).mpr (dvd_mul_right ..)
  obtain ⟨u,rfl⟩ := hd
  exact ⟨u,Nat.ModEq.mul_left_cancel' (by positivity : 3^r≠0) hv,hz⟩

theorem corrige (ht : 0<t) (hl : ¬3^(j+1) ∣ t) (h2 : 2^t ≡ 1 [MOD m])
    (h : a+3^r*2^d ≡ y [MOD 3^(r+(j+1))]) :
    ∃ e, e+1 < Nat.lcm (2*3^(j+1)) t ∧ 2^(d+e) ≡ 2^d [MOD m] ∧
      a+3^r*2^(d+e) ≡ y [MOD 3^(r+1+(j+1))] := by
  obtain ⟨u,hu,hv⟩ := extrae h
  have hx : ¬3 ∣ 2^d := fun hh => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hh)
  obtain ⟨e,he,hm,hc⟩ := giro ht hl h2 hx hu
  have hz := ((hc.of_dvd (pow_dvd_pow 3 (by omega : j+1≤j+2))).trans hu)
  have hp : Nat.Coprime (3^(j+1)) (2^d) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  have h1 : 2^e ≡ 1 [MOD 3^(j+1)] := Nat.ModEq.cancel_left_of_coprime hp (by rwa [mul_one])
  have h2' : 2 ∣ e := dvd_trans (dvd_mul_right ..) (orden h1)
  have h3 : 2 ∣ Nat.lcm (2*3^(j+1)) t :=
    dvd_trans (dvd_mul_right ..) (Nat.dvd_lcm_left ..)
  refine ⟨e,by omega,?_,?_⟩
  · rw [pow_add]
    simpa only [mul_one] using hm.mul_left (2^d)
  rw [pow_add 2 d e,show r+1+(j+1)=r+((j+1)+1) by omega]
  refine Nat.ModEq.trans ?_ hv
  rw [pow_add 3 r]
  exact (hc.mul_left' _).add_left _

#print axioms resta
#print axioms lineal
#print axioms extrae
#print axioms corrige
end
end Destino
