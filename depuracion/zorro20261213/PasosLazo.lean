/- Cada igualdad incondicional de índices tiene un camino bajo el mayor
   de los dos impares. Si se consulta q frente a 3q se pasa por 2q. -/
import IndiceOnce
import PersistenciaTecho

namespace PasosLazo
open TechoTerminal
variable {a b M : Nat}

def Con (M a b : Nat) := Red M (2*a-1) (2*b-1)

theorem menos (h : 0<a) (e : 2*(4*a-1)≤M) : Con M a (4*a-1) := by
  have c : Red M (3*a-1) (2*a-1) :=
    .baja (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))
  have p : Red M (6*a-2) (3*a-1) := .baja (by omega) (by omega) (Or.inl ⟨by omega,by omega⟩)
  have d : Red M (2*(4*a-1)-1) (6*a-2) :=
    .baja (by omega) (by omega) (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))
  exact .vuelta (.unir d (.unir p c))

theorem cambio (e : 2*b=3*a) (p : 0<a) (l : 2*b≤M) : Con M a b :=
  .vuelta (.baja (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))))

theorem mas (e : 4*b=3*a+1) (l : 2*a≤M) : Con M a b := by
  by_cases h : a=1
  · rw [h,show b=1 by omega]
    exact .base (by decide) (by omega)
  exact .baja (by omega) (by omega) (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))

def Respeta (C : Nat → Prop) (M : Nat) := ∀ {a b}, Con M a b → (C a ↔ C b)

open Ramas
def Dentro (k : Nat) (z p : Afin) := 2*p.1 ≤ k*z.1 && 2*p.2 ≤ k*z.2

theorem cota {p z : Afin} {k v : Nat}
    (e : Dentro k z p=true) (t : k*valor z v≤M) : 2*valor p v≤M := by
  simp only [Dentro,Bool.and_eq_true,decide_eq_true_eq] at e
  have j := Nat.mul_le_mul_right v e.1
  rw [Nat.mul_assoc,Nat.mul_assoc] at j
  have := e.2
  unfold valor at *
  rw [Nat.mul_add] at t
  omega

#print axioms menos
#print axioms cambio
#print axioms mas
#print axioms cota
end PasosLazo
