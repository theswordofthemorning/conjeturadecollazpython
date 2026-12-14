/- Dos posiciones relativas de Leonas. El par de testigos se conserva
   al desplazar una fecha, aunque la fórmula aplicable puede cambiar. -/
import TresCimas
namespace Conservacion
open Salidas

def Dos (x y z : Nat) := y=3*x+2 ∧ z=3*y+2
def Uno (x y z : Nat) := y=3*x+1 ∧ z=3*y+1
def Directa (x y z : Nat) := y=x ∨ y=z
def Certifica (x y z : Nat) := Directa x y z ∨ Uno x y z ∨ Dos x y z

theorem desde_dos {x y z : Nat} (h : Dos x y z) :
    (x%2=1 ∧ Dos (T x) (T y) (T z)) ∨ (x%2=0 ∧ Uno (T x) (T y) (T z)) := by
  unfold Dos at h
  unfold Dos Uno T
  split <;> split <;> split <;> omega

theorem desde_uno {x y z : Nat} (h : Uno x y z) : Directa (T x) (T y) (T z) := by
  unfold Uno at h
  unfold Directa T
  split <;> split <;> split <;> omega

theorem avanza {x y z : Nat} (h : Certifica x y z) :
    Certifica (T x) (T y) (T z) := by
  rcases h with (h|h)|h|h
  · exact Or.inl (Or.inl (congrArg T h))
  · exact Or.inl (Or.inr (congrArg T h))
  · exact Or.inl (desde_uno h)
  · rcases desde_dos h with h|h
    · exact Or.inr (Or.inr h.2)
    · exact Or.inr (Or.inl h.2)

theorem conserva {x y z : Nat} (h : Certifica x y z) (k : Nat) :
    Certifica (iterar k x) (iterar k y) (iterar k z) := by
  induction k generalizing x y z with
  | zero => exact h
  | succ k ih => exact ih (avanza h)

theorem visita {x y z : Nat} (h : Certifica x y z) :
    ∃ k, Directa (iterar k x) (iterar k y) (iterar k z) := by
  rcases h with h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,desde_uno h⟩
  · obtain ⟨s,q,e,hq⟩ := Cimas.quita (show x+1>0 by omega)
    unfold Dos at h
    exact ⟨s+2,Cimas.alterna x y z s q e (by omega) (by omega) hq⟩
#print axioms desde_dos
#print axioms desde_uno
#print axioms conserva
#print axioms visita
end Conservacion
