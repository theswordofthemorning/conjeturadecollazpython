import TiempoRapido
import Level.Count.Header.HeaderBase
import Level.Descent.Landings.FirstAt
import Level.Descent.Base.HeightReserve

/-!
  Dos letras impares bastan para entrar en el intervalo abierto.
  La segunda se ajusta en un ciclo de seis posiciones módulo 9.
-/
namespace Rapidez
open Finset Ratón.Flexible
variable {a b c d e i j k r s t x y z n u v N L H K : ℕ}
local notation "U" => (10000000:ℕ)
local notation "W" => (1000000:ℕ)
local notation "A" => (24082246:ℕ)
local notation "B" => (17411012:ℕ)
noncomputable section
open CollatzPosDens CollatzLocal
open scoped Classical
variable {S : Finset ℕ} {V : ℕ → Prop}
open FourRoute CollatzPosDens.Level.FixedTime
open CollatzLocal.Fold Gate Ceiling

theorem elige (hx : 0<x) (hn : 256*x≤N) :
    ∃ e≥11, 2^e*x < 9*N ∧ 9*N≤2*(2^e*x) := by
  let t := (9*N-1)/x
  have he : 2^11≤t := (Nat.le_div_iff_mul_le hx).mpr (by norm_num;omega)
  have ht : t≠0 := by omega
  refine ⟨Nat.log 2 t,Nat.le_log_of_pow_le (by decide) he,?_,?_⟩
  · have hh := (Nat.le_div_iff_mul_le hx).mp
      (show 2^Nat.log 2 t≤(9*N-1)/x from Nat.pow_log_le_self 2 ht)
    omega
  have hh := (Nat.div_lt_iff_lt_mul hx).mp
    (show (9*N-1)/x < 2^(Nat.log 2 t+1) from Nat.lt_pow_succ_log_self (by decide) t)
  rw [pow_succ',Nat.mul_assoc] at hh
  omega

theorem pareja (hx : ¬3 ∣ x) (he : 11≤e) :
    ∃ i j, 3 ≤ i ∧ 3≤j ∧ i+j=e ∧ 2^e*x ≡ 2^j+3 [MOD 9] := by
  have hu : ¬3 ∣ 2^e*x+6 := by
    rw [←Nat.dvd_add_iff_left (by decide : 3 ∣ 6)]
    exact fun h => (Nat.prime_three.dvd_mul.mp h).elim
      (fun hd => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)) hx
  obtain ⟨d,hd,hm⟩ := Header.cycle 1 (e-8) hu
  refine ⟨8-d,e-8+d,by omega,by omega,by omega,?_⟩
  rw [←pow_add] at hm
  have hh := hm.symm.add_right 3
  rw [show 2^e*x+6+3=2^e*x+9 by omega] at hh
  exact Nat.add_modEq_right.symm.trans hh

theorem intermedio (hi : 3 ≤ i) (hj : 3≤j)
    (hm : 2^(i+j)*x ≡ 2^j+3 [MOD 9]) :
    ∃ y z, 3*y+1=2^i*x ∧ 3*z+1=2^j*y ∧ Odd y ∧ Odd z := by
  rw [Nat.add_comm i,pow_add,Nat.mul_assoc] at hm
  have hb : 2^i*x ≡ 1 [MOD 3] := by
    apply Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 3 2 by decide).pow_right j)
    rw [mul_one]
    exact (hm.of_dvd (by decide : 3 ∣ 9)).trans Nat.add_modEq_right
  change 2^i*x%3=1 at hb
  have hd : 2 ∣ 2^i*x := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  obtain ⟨y,hy,ho⟩ : ∃ y, 3*y+1=2^i*x ∧ Odd y := ⟨2^i*x/3,by omega,Nat.odd_iff.mpr (by omega)⟩
  rw [←hy,mul_add,mul_one,mul_left_comm,add_comm (2^j)] at hm
  have hq := Nat.ModEq.add_right_cancel' _ hm
  have hq' : 3*(2^j*y)%9=3%9 := hq
  have hd' : 2 ∣ 2^j*y := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  exact ⟨y,2^j*y/3,hy,by omega,ho,Nat.odd_iff.mpr (by omega)⟩

#print axioms elige
#print axioms pareja
#print axioms intermedio
end
end Rapidez
