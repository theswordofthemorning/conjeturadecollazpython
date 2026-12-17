/- Sucesión de marcas en la clase 6 módulo 512 y transferencia a
   los récords consecutivos desde cualquier origen. -/
import IntercalarPrecio
namespace BloqueIntermedio
open Salidas PrimeraMarca EsperaMarcas
variable {a n k x i j : Nat}

def Siguiente (n k j : Nat) := n<k ∧ 0<j ∧ iterar j (27*n+20)=27*k+20 ∧
  ∀ t l, 0<t → t<j → iterar t (27*n+20)=27*l+20 → l≤n

theorem nueve (a : Nat) : Siguiente (512*a+6) (729*a+9) 9 := by
  have sig (b : Nat) : iterar (b+1) (27*(512*a+6)+20)=T (iterar b (27*(512*a+6)+20)) :=
    by rw [sumar]; rfl
  have q1 : iterar 1 (27*(512*a+6)+20)=6912*a+91 := by
    rw [sig 0]
    change T (27*(512*a+6)+20)=_
    rw [T]; split <;> omega
  have q2 : iterar 2 (27*(512*a+6)+20)=10368*a+137 := by
    rw [sig 1,q1]
    rw [T]; split <;> omega
  have q3 : iterar 3 (27*(512*a+6)+20)=15552*a+206 := by
    rw [sig 2,q2]
    rw [T]; split <;> omega
  have q4 : iterar 4 (27*(512*a+6)+20)=7776*a+103 := by
    rw [sig 3,q3]
    rw [T]; split <;> omega
  have q5 : iterar 5 (27*(512*a+6)+20)=11664*a+155 := by
    rw [sig 4,q4]
    rw [T]; split <;> omega
  have q6 : iterar 6 (27*(512*a+6)+20)=17496*a+233 := by
    rw [sig 5,q5]
    rw [T]; split <;> omega
  have q7 : iterar 7 (27*(512*a+6)+20)=26244*a+350 := by
    rw [sig 6,q6]
    rw [T]; split <;> omega
  have q8 : iterar 8 (27*(512*a+6)+20)=13122*a+175 := by
    rw [sig 7,q7]
    rw [T]; split <;> omega
  have q9 : iterar 9 (27*(512*a+6)+20)=19683*a+263 := by
    rw [sig 8,q8]
    rw [T]; split <;> omega
  refine ⟨by omega,by omega,by omega,?_⟩
  intro j l g u e
  apply Nat.le_of_not_lt
  intro b
  have : j≠1 := by intro t; rw [t,q1] at e; omega
  have : j≠2 := by intro t; rw [t,q2] at e; omega
  have : j≠3 := by intro t; rw [t,q3] at e; omega
  have : j≠4 := by intro t; rw [t,q4] at e; omega
  have : j≠5 := by intro t; rw [t,q5] at e; omega
  have : j≠6 := by intro t; rw [t,q6] at e; omega
  have : j≠7 := by intro t; rw [t,q7] at e; omega
  have : j≠8 := by intro t; rw [t,q8] at e; omega
  omega

theorem heredar (p : Fecha (24*n+16) x n i) (s : Siguiente n k j) :
    Fecha (24*k+16) x k (i+j) := by
  obtain ⟨z,w⟩ := VentanaRecord.criterio.mp p
  obtain ⟨b,g,t,v⟩ := s
  apply VentanaRecord.criterio.mpr
  have e : iterar (i+j+2) x=27*k+20 := by
    rw [show i+j+2=i+2+j by omega,sumar (i+2),z,t]
  refine ⟨e,?_⟩
  intro l u r q
  by_cases h : l<i
  · have := w l h r q
    omega
  by_cases d : l=i
  · subst l
    omega
  have a₁ : iterar (l-i) (27*n+20)=27*r+20 := by
    rw [← z,← sumar,show i+2+(l-i)=l+2 by omega,q]
  have := v _ _ (by omega) (by omega) a₁
  omega

end BloqueIntermedio
#print axioms BloqueIntermedio.nueve
#print axioms BloqueIntermedio.heredar
