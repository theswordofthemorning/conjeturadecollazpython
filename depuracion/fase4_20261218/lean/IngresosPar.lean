import SaltoPar
import AvancePar

/- Dos accesos independientes al origen. Cada uno se acredita para toda
   su clase ternaria sin hipótesis sobre las tablas de longitudes. -/
namespace DobleIngreso
open Salidas Reinicios RelojPar
set_option exponentiation.threshold 1800
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def base (b : Bool) : ℕ := if b then 123284424529481 else 123284301315487
def resto (b : Bool) : ℕ :=
  if b then 43508711719519843125678 else 36433257146539181743835
def visita (b : Bool) (v : ℕ) := 2^48*((base b+2^635*v+1)/3^48)-1

theorem huella (b : Bool) : iterar 619 (base b)=524287 ∧ peso 619 (base b)=373 := by
  cases b <;> decide +kernel

theorem seleccion (b : Bool) (v : ℕ) :
    3^48 ∣ (base b)+2^635*v+1 ↔ v%3^48=resto b := by
  have q : (base b)+2^635*resto b+1 ≡ 0 [MOD 3^48] := by cases b <;> decide +kernel
  have c : resto b < 3^48 := by cases b <;> decide +kernel
  rw [← Nat.modEq_zero_iff_dvd]
  constructor
  · intro d
    have f := Nat.ModEq.add_right_cancel' 1 (d.trans q.symm)
    have m := Nat.ModEq.add_left_cancel' (base b) f
    have g := Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.gcd (3^48) (2^635)=1) m
    exact Eq.trans g (Nat.mod_eq_of_lt c)
  · intro d
    have r : v ≡ resto b [MOD 3^48] := d.trans (Nat.mod_eq_of_lt c).symm
    exact (((r.mul_left (2^635)).add_left (base b)).add_right 1).trans q

theorem entrada {b : Bool} {v : ℕ} (h : v%3^48=resto b) :
    0 < visita b v ∧ visita b v < origen 524287 373 v ∧
      iterar 667 (visita b v) = origen 524287 373 v := by
  have d := (seleccion b v).mpr h
  let a := ((base b)+2^635*v+1)/3^48
  have f : 3^48*a = (base b)+2^635*v+1 := Nat.mul_div_cancel' d
  have c : 1 < 2^48*a := by
    have l : 0 < a := Nat.pos_of_ne_zero (by intro t; rw [t,mul_zero] at f; exact (Nat.succ_ne_zero _ f.symm))
    exact lt_of_lt_of_le (by decide +kernel : 1 < 2^48) (Nat.le_mul_of_pos_right _ l)
  have e : visita b v+1 = 2^48*a := by
    change 2^48*a-1+1=2^48*a
    exact Nat.sub_add_cancel c.le
  have paso : iterar 48 (visita b v)=(base b)+2^635*v :=
    Nat.add_right_cancel ((ImparesSocio.racha e).trans f)
  have l : 1 < visita b v+1 := e.symm ▸ c
  refine ⟨Nat.lt_of_succ_lt_succ l,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=3^48)
    calc
      _ < 3^48*(visita b v+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity)
      _ = 2^48*(3^48*a) := by rw [e,mul_left_comm]
      _ = 2^48*((base b)+1)+2^683*v := by rw [f,add_right_comm _ _ 1,mul_add,←mul_assoc,←pow_add]
      _ < 3^48*524287+(3^48*(2^16*3^373))*v :=
        Nat.add_lt_add_of_lt_of_le (by cases b <;> decide +kernel) (Nat.mul_le_mul_right _ (by decide +kernel))
      _ = 3^48*origen 524287 373 v := by rw [origen,mul_add]; ring
  · rw [show 667=48+619 by decide,sumar,paso,
      show 2^635*v=2^619*(2^16*v) by rw [←mul_assoc,←pow_add],
      (alzar 619 _ _).1,(huella b).1,(huella b).2,origen,mul_left_comm]


#print axioms huella
#print axioms seleccion
#print axioms entrada
end DobleIngreso
