import RestoElegido
import Level.FormA.VdC

/-!
  Una vuelta se elige sin variar el factor ajeno a 6. Se aplica
  el orden exacto de 2 que usa Banthia en Level.FormA.VdC.
-/
namespace Destino
open Finset CollatzLocal Narrow Compact Fold Fold.Header FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
variable {x y z u v a b c d i j k m t s r D R P B N M : ℕ}
variable {L Q e h : ℕ}

theorem vuelta (x y : ℕ) (hx : ¬3 ∣ x) (hy : ¬3 ∣ y) (j : ℕ) :
    ∃ e < 2*3^j, x*2^e ≡ y [MOD 3^(j+1)] := by
  obtain ⟨s,_,hs⟩ := Header.cycle j 0 hx
  rw [pow_zero,one_mul] at hs
  obtain ⟨e,he,h⟩ := Header.cycle j s hy
  exact ⟨e,he,((hs.symm).mul_right _).trans h⟩

theorem orden (h : 2^e ≡ 1 [MOD 3^(j+1)]) : 2*3^j ∣ e := by
  have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hz
  rw [←CollatzPosDens.Level.DesignP.orderOf_two]
  exact orderOf_dvd_of_pow_eq_one hz

theorem divisor (ht : ¬ 3^(j+1) ∣ t) :
    Nat.gcd (2*3^(j+1)) t ∣ 2*3^j := by
  have hg : Nat.gcd (3^(j+1)) t ≠ 3^(j+1) := by
    intro h
    exact ht (h ▸ Nat.gcd_dvd_right (3^(j+1)) t)
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (Nat.gcd_dvd_left (3^(j+1)) t)
  have hlt : k≤j := by
    by_contra! h
    rw [show k=j+1 by omega] at he
    exact hg he
  refine (Nat.gcd_mul_left_dvd_mul_gcd t _ _).trans
    (Nat.mul_dvd_mul (Nat.gcd_dvd_left ..) ?_)
  rw [he]
  exact pow_dvd_pow 3 hlt

theorem potencia (hu : u^t ≡ 1 [MOD m]) (h : a ≡ b [MOD t]) :
    u^a ≡ u^b [MOD m] := by
  have aux (k : ℕ) : u^k ≡ u^(k%t) [MOD m] := by
    have he := (hu.pow (k/t)).mul_left (u^(k%t))
    rwa [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] at he
  exact (aux a).trans (by rw [show a%t=b%t from h];exact (aux b).symm)

theorem giro (ht : 0<t) (hl : ¬3^(j+1) ∣ t) (h2 : 2^t ≡ 1 [MOD m])
    (hx : ¬3 ∣ x) (h : y ≡ x [MOD 3^(j+1)]) :
    ∃ e < Nat.lcm (2*3^(j+1)) t, 2^e ≡ 1 [MOD m] ∧ x*2^e ≡ y [MOD 3^(j+2)] := by
  have hy : ¬3 ∣ y := by
    rw [(h.of_dvd (dvd_pow_self 3 (by omega : j+1≠0))).dvd_iff (dvd_refl 3)]
    exact hx
  obtain ⟨k,_,hc⟩ := vuelta _ _ hx hy (j+1)
  have hc' := (hc.of_dvd (pow_dvd_pow 3 (by omega : j+1≤j+2))).trans h
  have hp := ((Nat.prime_three.coprime_iff_not_dvd.mpr hx).pow_left (j+1))
  have hs : 2^k ≡ 1 [MOD 3^(j+1)] :=
    Nat.ModEq.cancel_left_of_coprime hp (by rwa [mul_one])
  have hz : k ≡ 0 [MOD Nat.gcd (2*3^(j+1)) t] :=
    Nat.modEq_zero_iff_dvd.mpr ((divisor hl).trans (orden hs))
  let w := Nat.chineseRemainder' hz
  refine ⟨w, Nat.chineseRemainder'_lt_lcm hz (by positivity) ht.ne',?_,?_⟩
  · exact (potencia h2 w.property.2).trans (by rw [pow_zero])
  have hu : 2^(2*3^(j+1)) ≡ 1 [MOD 3^(j+2)] := by
    rw [mul_comm,←Nat.totient_prime_pow_succ Nat.prime_three]
    exact Nat.ModEq.pow_totient ((show Nat.Coprime 2 3 by decide).pow_right _)
  exact ((potencia hu w.property.1).mul_left x).trans hc

#print axioms vuelta
#print axioms orden
#print axioms divisor
#print axioms potencia
#print axioms giro
end
end Destino
