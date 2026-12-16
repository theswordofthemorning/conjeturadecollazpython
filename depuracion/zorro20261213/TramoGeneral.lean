/- Desde cualquier entrada dos módulo tres, separar la racha impar
   y los dos pasos siguientes. -/
import RetornoElegido
namespace TramoGeneral
open Salidas VecinasPrefijo TerminalesHuella RachaVisitante

def Bloque (a j r b : Nat) :=
  a%3=2 ∧ b≤1 ∧ ∃ u, a+1=2^r*u ∧ u%2=1 ∧ 36*j+9=3^(r+b)*u

variable {a j r b i u : Nat}

theorem impar (h : u%2=1) (r : Nat) : 3^r*u%2=1 := by
  rw [Nat.mul_mod,Nat.pow_mod,h]
  simp

theorem posible (t : a%3=2) (g : a%4≠0 ∨ a%9=8) : ∃ j r b, Bloque a j r b := by
  obtain ⟨r,u,p,o⟩ := factor (a:=a+1) (by omega)
  have z := TerminalesHuella.tres (n:=r) (u:=u) (by omega)
  have w := impar o r
  have y : 3^r*u%3=0 ∧ (3^r*u%4=1 → 3^r*u%9=0) := by
    cases r with
    | zero => omega
    | succ r =>
      rw [Nat.pow_succ',Nat.mul_assoc,show u=3*(u/3) by omega,Nat.mul_left_comm (3^r)]
      omega
  by_cases h : 3^r*u%4=1
  · have := y.2 h
    exact ⟨(3^r*u)/36,r,0,t,by omega,u,p,o,by change 36*(3^r*u/36)+9=3^r*u; omega⟩
  refine ⟨(3^r*u)/12,r,1,t,by omega,u,p,o,?_⟩
  rw [Nat.pow_succ',Nat.mul_assoc]
  omega

theorem antes (t : a%3=2) (p : a+1=2^r*u) (g : 0<i) (q : i≤r) :
    iterar i a%9≠2 := by
  have y := TerminalesHuella.tres (n:=r) (u:=u) (by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le q
  rw [Nat.pow_add,Nat.mul_assoc] at p
  have e := Triangulo.racha i a (2^v*u) p
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  rw [Nat.pow_succ',Nat.mul_assoc,show u=3*(u/3) by omega,
      Nat.mul_left_comm (2^v) 3,Nat.mul_left_comm (3^w) 3] at e
  omega

theorem primero (w : Bloque a j r b) :
    iterar (r+2) a=9*j+2 ∧ ∀ i, 0<i → i<r+2 → iterar i a%9≠2 := by
  obtain ⟨t,u,v,p,o,e⟩ := w
  have m : 3^r*v=4*(9*j+2)+1 ∨ 3*(3^r*v)=4*(9*j+2)+1 := by
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · left;change 36*j+9=3^r*v at e;omega
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    omega
  have y := Triangulo.racha r a v p
  have g := impar o r
  constructor
  · rw [sumar r 2]; exact Triangulo.fin (by omega)
  intro i h l
  by_cases c : i≤r
  · exact antes t p h c
  rw [show i=r+1 by omega,sumar r 1]
  change T (iterar r a)%9≠2
  unfold T
  split <;> omega

#print axioms posible
#print axioms antes
#print axioms primero
end TramoGeneral
