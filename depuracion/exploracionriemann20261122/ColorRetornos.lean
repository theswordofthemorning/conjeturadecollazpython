import VicunasCorte
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.Group

namespace ColorRetornos

/-- Igualdad del reloj multiplicativo en dos fechas. En la aplicación los
elementos del grupo son las unidades 2 y 3 módulo un entero coprimo con 6. -/
theorem igualdad_reloj {G : Type*} [CommGroup G] (u v : G) (i s h q : ℕ)
    (e : u^(i+h)/v^(s+q)=u^i/v^s) : u^h=v^q := by
  rw [pow_add,pow_add,mul_div_mul_comm] at e
  have hf : (u^i/v^s)*(u^h/v^q)=(u^i/v^s)*1 := by simpa using e
  exact div_eq_one.mp (mul_left_cancel hf)

open VicunasMenores

/-- Un caso donde la distancia uno sí se excluye en una órbita inyectiva. -/
theorem vecinos (u : ℕ) : I 3 (8*u+4)=I 3 (8*u+5) ∧
    S 3 (8*u+4)=S 3 (8*u+5) := by
  have hp := traslado 3 4 u
  have hq := traslado 3 5 u
  have h₁ : I 3 4=2 ∧ S 3 4=1 := by decide
  have h₂ : I 3 5=2 ∧ S 3 5=1 := by decide
  rw [Nat.add_comm (8*u) 4, Nat.add_comm (8*u) 5]
  change I 3 (4+2^3*u)=I 3 (5+2^3*u) ∧ S 3 (4+2^3*u)=S 3 (5+2^3*u)
  rw [hp.1,hq.1,hp.2,hq.2,h₁.1,h₂.1,h₁.2,h₂.2]
  exact ⟨rfl,rfl⟩

/-- Dos fechas de un tramo real con dos pasos impares previos en ambas visitas. -/
theorem ejemplo : I 2 2182171=4909886 ∧ I 86 2182171=4920182 ∧
    S 84 4909886=53 ∧ S 2 2182171=2 ∧ S 2 (I 84 2182171)=2 ∧
    Nat.gcd (2^84-3^53 + (3^53-2^84)) (4920182-4909886)=11 := by decide +kernel

end ColorRetornos

#print axioms ColorRetornos.igualdad_reloj
#print axioms ColorRetornos.vecinos
#print axioms ColorRetornos.ejemplo
