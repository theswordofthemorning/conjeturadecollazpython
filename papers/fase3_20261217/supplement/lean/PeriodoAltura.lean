/- Un valor en un ciclo de d pasos es menor que 4^d.
   Se usa el período indicado, sin exigir que sea primitivo. -/
import SumaPeriodos
namespace PeriodoAltura
open Salidas PalabrasExcursion CicloTecho
variable {x d w : Nat}

theorem peso (g : 0<x) (b : 0<d) (p : iterar d x=x) : 3^(cuenta d x)<2^d := by
  have t := CapasPrefijos.multiplicador d x
  rw [p] at t
  have u := Nat.le_of_mul_le_mul_right t g
  have y : 3^(cuenta d x)%2=1 := by rw [Nat.pow_mod]; simp
  have z : 2^d%2=0 := by
    cases d with
    | zero => omega
    | succ d => rw [Nat.pow_succ]; omega
  omega

theorem altura (g : 0<x) (b : 0<d) (p : iterar d x=x) : x<4^d := by
  have t := peso g b p
  have u := RetornoExcursion.final d x
  rw [p,Nat.mul_add] at u
  have h := Nat.mul_le_mul_right x (show 3^(cuenta d x)+1≤2^d by omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  have y := Nat.mul_le_mul_right (2^d) (Nat.le_of_lt t)
  rw [show 4=2*2 by rfl,Nat.mul_pow]
  omega

theorem todos (p : Ciclo x d) (i : Nat) : iterar i x<4^d := by
  apply altura (Nat.lt_trans (by decide) (p.2.2 i)) p.1
  rw [← sumar,Nat.add_comm i,sumar,p.2.1]

theorem grande (p : Ciclo x d) (h : 2^w≤x) : w<2*d := by
  have a : x<4^d := todos p 0
  rw [show 4=2^2 by rfl,← Nat.pow_mul] at a
  apply Nat.lt_of_not_ge
  intro t
  have := Nat.pow_le_pow_right (by decide : 0<2) t
  omega

end PeriodoAltura
#print axioms PeriodoAltura.peso
#print axioms PeriodoAltura.altura
#print axioms PeriodoAltura.todos
#print axioms PeriodoAltura.grande
