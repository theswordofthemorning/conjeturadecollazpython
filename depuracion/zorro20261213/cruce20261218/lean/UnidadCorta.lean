import PrimeraLarga
import LectorMovil

/-! Todo entero positivo ofrece una diana permitida en a lo sumo su
  longitud binaria más un paso. Al leer un mínimo bastan los relojes
  enteros ya elegidos para el laboratorio. -/
namespace Longitud
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open Salidas Reinicios
open scoped Classical
noncomputable section
variable {p q : Pt} {x P : ℝ} {n j a b w r k N m t : ℕ}
variable {C i d u z : ℕ} {U V F : ℕ → Prop}
open Auditoria Auditoria.Arbol Filter Topology
open CollatzLocal CollatzLocal.Descent CollatzLocal.Narrow.TailDensity
open CollatzLocal.Power
local notation "ℓ" => Ritmo.rango
variable {L M : ℕ} {ρ ε π : ℝ}
variable {H X T D : ℕ}
open CollatzLocal.Ceiling
variable {B : ℕ}
local notation "clk" => CollatzLocal.Power.clock
open CollatzPosDens Raices IgualdadIdentitaria

theorem inmediata (hu : 0<u) :
    ∃ s≤ℓ u+2, 0<collatz^[s] u ∧ collatz^[s] u≤rim u ∧ ¬3 ∣ collatz^[s] u := by
  by_cases hv : 3 ∣ u
  · obtain ⟨j,r,hr,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hu.ne'
    have hq : 2^j ≤ 2^j*r := Nat.le_mul_of_pos_right _ hr.pos
    have hh : r ≤ 2^j*r := Nat.le_mul_of_pos_left _ (by positivity)
    have hl : j ≤ ℓ (2^j*r) := Nat.le_log_of_pow_le (by decide) hq
    refine ⟨2+j,by omega,?_⟩
    rw [Function.iterate_add_apply,collatz_iterate_two_pow_mul]
    have he : collatz^[2] r=(3*r+1)/2 := by
      change collatz (collatz r)=_
      rw [collatz_of_odd hr]
      have h := Nat.odd_iff.mp hr
      rw [collatz,ite_eq_left (by omega : (3*r+1)%2=0)]
    refine ⟨?_,?_,odd_stays_unit hr 1⟩
    · rw [he];have := hr.pos;omega
    rw [he];unfold rim;omega
  refine ⟨0,by omega,hu,?_,hv⟩
  rw [Function.iterate_zero_apply]
  unfold rim
  omega

theorem reloj_largo (ha : 0<a) (hu : a≤u) :
    ⌊(10.42819:ℝ)*Real.log ((u:ℝ)/a)⌋₊ ≤ Lector.largo u := by
  have hp := ha.trans_le hu
  have hv : Real.log ((u:ℝ)/a) ≤ Real.log u :=
    Real.log_le_log (by positivity) (div_le_self (by positivity) (by exact_mod_cast ha))
  have hl : Real.log u ≤ ((ℓ u:ℝ)+1)*Real.log 2 := by
    have h := Real.log_le_log (by positivity : (0:ℝ)<u)
      (Nat.cast_le (α:=ℝ) |>.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) u).le)
    push_cast at h
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hd : 72283*((ℓ u:ℝ)+1) ≤ 10000*Lector.largo u := by
    exact_mod_cast (show 72283*(ℓ u+1) ≤ 10000*Lector.largo u by
      unfold Lector.largo Ritmo.rango;omega)
  refine Nat.floor_le_of_le ?_
  linarith only [hv,hl,hd,Nat.cast_nonneg (α:=ℝ) (ℓ u),
    mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (show 0 ≤ (ℓ u:ℝ)+1 by positivity)]

theorem reloj_doble (hu : 0<u) (hz : 2^(4*u) ≤ z) : ℓ u+2 ≤ Lector.doble z := by
  have h : 2^(ℓ u+2) ≤ ℓ z := by
    rw [pow_add,Nat.mul_comm]
    exact (Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 hu.ne')).trans
      (Nat.le_log_of_pow_le (by decide) hz)
  exact Nat.le_log_of_pow_le (by decide) h

def ver (u z : ℕ) := Lector.respuesta Lector.largo Lector.doble Lector.doble z=u

theorem lectura {s : ℕ} (hm : Minimo u) (hs : s≤ℓ u+2) (ha : 0<a) (hx : collatz^[s] u=a)
    (he : Entra 10.42819 a a z) (hz : 2^(4*u) ≤ z) : ver u z := by
  obtain ⟨t,ht,hq⟩ := he
  have hb := reloj_doble hm.1 hz
  have hu : u<2^(19+Lector.doble z) :=
    (Nat.lt_pow_succ_log_self (by decide : 1<2) _).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold Ritmo.rango at hb;omega))
  exact Lector.coincide hm (Lector.lectura.mpr ⟨Letras.necesario hm hu,hm.1,t,
    hq.trans (reloj_largo ha (ht.start le_rfl)),s,hs.trans hb,ht.1.trans hx.symm⟩)

end
#print axioms inmediata
#print axioms reloj_largo
#print axioms reloj_doble
#print axioms lectura
end Longitud
