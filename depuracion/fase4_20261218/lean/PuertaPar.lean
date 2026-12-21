import CentroPar

/- La coincidencia de la fecha 16 se prolonga hacia atrás hasta el
   propio origen. Las constantes de abajo se reevalúan en el núcleo. -/
namespace RelojPar
open Salidas Reinicios
set_option exponentiation.threshold 1800
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def semilla : ℕ := 449702613671
def residuo : ℕ := 6818501580835830
def visita (v : ℕ) := 2^34*((semilla+2^627*v+1)/3^34)-1

theorem huella :
    iterar 611 semilla=489583 ∧ peso 611 semilla=373 ∧
    iterar 627 semilla=1323371 ∧ peso 627 semilla=384 := by
  decide +kernel

theorem seleccion (v : ℕ) :
    3^34 ∣ semilla+2^627*v+1 ↔ v%3^34=residuo := by
  have q : semilla+2^627*residuo+1 ≡ 0 [MOD 3^34] := by decide +kernel
  have c : residuo < 3^34 := by decide +kernel
  rw [← Nat.modEq_zero_iff_dvd]
  constructor
  · intro d
    have f := Nat.ModEq.add_right_cancel' 1 (d.trans q.symm)
    have m := Nat.ModEq.add_left_cancel' semilla f
    have g := Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.gcd (3^34) (2^627)=1) m
    exact Eq.trans g (Nat.mod_eq_of_lt c)
  · intro d
    have r : v ≡ residuo [MOD 3^34] := d.trans (Nat.mod_eq_of_lt c).symm
    exact (((r.mul_left (2^627)).add_left semilla).add_right 1).trans q

theorem entrada {v : ℕ} (h : v%3^34=residuo) :
    0 < visita v ∧ visita v < origen 489583 373 v ∧
      iterar 645 (visita v) = origen 489583 373 v := by
  have d := (seleccion v).mpr h
  let a := (semilla+2^627*v+1)/3^34
  have f : 3^34*a = semilla+2^627*v+1 := Nat.mul_div_cancel' d
  have c : 1 < 2^34*a := by
    have l : 0 < a := Nat.pos_of_ne_zero (by intro t; rw [t,mul_zero] at f; exact (Nat.succ_ne_zero _ f.symm))
    exact lt_of_lt_of_le (by decide +kernel : 1 < 2^34) (Nat.le_mul_of_pos_right _ l)
  have e : visita v+1 = 2^34*a := by
    change 2^34*a-1+1=2^34*a
    exact Nat.sub_add_cancel c.le
  have b : iterar 34 (visita v)=semilla+2^627*v :=
    Nat.add_right_cancel ((ImparesSocio.racha e).trans f)
  have l : 1 < visita v+1 := e.symm ▸ c
  refine ⟨Nat.lt_of_succ_lt_succ l,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=3^34)
    calc
      _ < 3^34*(visita v+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity)
      _ = 2^34*(3^34*a) := by rw [e,mul_left_comm]
      _ = 2^34*(semilla+1)+2^661*v := by rw [f,add_right_comm _ _ 1,mul_add,←mul_assoc,←pow_add]
      _ < 3^34*489583+(3^34*(2^16*3^373))*v :=
        Nat.add_lt_add_of_lt_of_le (by decide +kernel) (Nat.mul_le_mul_right _ (by decide +kernel))
      _ = 3^34*origen 489583 373 v := by rw [origen,mul_add]; ring
  · rw [show 645=34+611 by decide,sumar,b,
      show 2^627*v=2^611*(2^16*v) by rw [←mul_assoc,←pow_add],
      (alzar 611 _ _).1,huella.1,huella.2.1,origen,mul_left_comm]

theorem progresion (t : ℕ) :
    let v := residuo+3^34*t
    0 < visita v ∧ visita v < origen 489583 373 v ∧
      iterar 645 (visita v) = origen 489583 373 v := by
  apply entrada
  rw [Nat.add_mul_mod_self_left]
  decide +kernel

#print axioms huella
#print axioms seleccion
#print axioms entrada
#print axioms progresion
end RelojPar
