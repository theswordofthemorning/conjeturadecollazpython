/- Para prefijos con al menos dos tercios de impares, la
   corrección al devolver la ganancia es menor que nueve. -/
import VentanaMarcas
namespace AlturaMarcas
open Salidas PalabrasExcursion
variable {h x y r : Nat}

def Denso (h x : Nat) := ∀ i, i≤h → 2*i≤3*cuenta i x

theorem geometrica (p : 2*h≤3*r) : 27^h*2^h≤26^h*3^r := by
  apply Nat.le_of_not_lt
  intro a
  have b := Nat.pow_lt_pow_left a (by decide : 3≠0)
  apply Nat.not_le.mpr b
  calc
    _ = ((27*2)^3)^h := by rw [← Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm h,Nat.pow_mul]
    _ ≤ (26^3*3^2)^h := Nat.pow_le_pow_left (by decide) _
    _ = (26^h)^3*3^(2*h) := by rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm 3 h,Nat.pow_mul,Nat.pow_mul 3]
    _ ≤ (26^h)^3*3^(3*r) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) p)
    _ = (26^h*3^r)^3 := by rw [Nat.mul_pow,Nat.mul_comm 3 r,Nat.pow_mul 3]

theorem paso {A B C : Nat} (p : A≤B) (s : A*x+9*B≤C) :
    (54*A)*T x+9*(26*3^(x%2)*B)≤27*3^(x%2)*C := by
  have q : 2*T x≤3*x+1 := by unfold T; split <;> omega
  by_cases u : x%2=0
  · have t : 2*T x=x := by unfold T; split <;> omega
    rw [u,Nat.pow_zero,show 54*A*T x=27*A*(2*T x) by
      rw [show 54=27*2 by decide]; ac_rfl,t,Nat.mul_assoc 27 A]
    omega
  have m := Nat.mul_le_mul_left A q
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm A 3] at m
  rw [show x%2=1 by omega,Nat.pow_one,
    show 54*A*T x=27*(A*(2*T x)) by rw [show 54=27*2 by decide]; ac_rfl]
  omega

theorem resto (p : Denso h x) :
    (27^h*2^h)*iterar h x+9*(26^h*3^(cuenta h x))≤27^h*3^(cuenta h x)*(x+9) := by
  induction h with
  | zero => simp [iterar,cuenta]
  | succ h ih =>
    have q := paso (geometrica (p h (by omega))) (ih (fun i t => p i (by omega)))
    rw [BalanceImpares.anadir,Nat.pow_add 3,Nat.pow_succ',Nat.pow_succ',
      Nat.pow_succ',sumar h 1]
    change _*T (iterar h x)+_≤_
    rw [show 54=27*2 by decide] at q
    refine Nat.le_trans ?_ (Nat.le_trans q ?_) <;> apply Nat.le_of_eq <;> ac_rfl

theorem correccion (p : Denso h x) :
    2^h*iterar h x<3^(cuenta h x)*(x+9) := by
  have a := resto p
  have b := Nat.mul_pos (Nat.pow_pos (n:=h) (by decide : 0<26))
    (Nat.pow_pos (n:=cuenta h x) (by decide : 0<3))
  rw [Nat.mul_assoc (27^h), Nat.mul_assoc (27^h)] at a
  exact Nat.lt_of_mul_lt_mul_left (show 27^h*(2^h*iterar h x)<27^h*(3^(cuenta h x)*(x+9)) by omega)

theorem cerca (p : Denso h x) (w : cuenta h x=cuenta h y)
    (s : iterar h x=iterar h y) : y<x+9 := by
  have t := correccion p
  rw [w,s] at t
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (CapasPrefijos.multiplicador h y) t)

theorem inyectiva (p : Denso h x) (q : Denso h y) (w : cuenta h x=cuenta h y)
    (s : iterar h x=iterar h y) (b : x%16=y%16) : x=y := by
  have := cerca p w s
  have := cerca q w.symm s.symm
  omega

theorem techo (h x : Nat) : 2^h*(iterar h x+1)≤3^h*(x+1) := by
  induction h with
  | zero => simp [iterar]
  | succ h ih =>
    have s : 2*(T (iterar h x)+1)≤3*(iterar h x+1) := by unfold T; split <;> omega
    rw [Nat.pow_succ,Nat.pow_succ',sumar h 1,Nat.mul_assoc,Nat.mul_assoc 3]
    refine Nat.le_trans (Nat.mul_le_mul_left _ s) ?_
    rw [Nat.mul_left_comm _ 3]
    exact Nat.mul_le_mul_left _ ih

end AlturaMarcas
#print axioms AlturaMarcas.geometrica
#print axioms AlturaMarcas.paso
#print axioms AlturaMarcas.resto
#print axioms AlturaMarcas.correccion
#print axioms AlturaMarcas.cerca
#print axioms AlturaMarcas.inyectiva
#print axioms AlturaMarcas.techo
