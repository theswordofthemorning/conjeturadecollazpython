/- Reformulación de las obligaciones por llegada a un extremo inicial.
   El extremo de destino puede pertenecer a otra pareja pendiente. -/
import PlazoVecinas
namespace PuertosHuella
open Salidas RaicesGrafo Copa HuellaPrefijo InduccionAisladas InduccionVecinas
open FalloMenor InyeccionRaices

def Puerto (k z : Nat) := (z%9=2 ∧ z<9*k+2) ∨ (z%81=20 ∧ z<81*k+20)
instance (k z : Nat) : Decidable (Puerto k z) := by unfold Puerto; infer_instance

theorem equivale {k z : Nat} : Puerto k z ↔ ∃ m, m<k ∧ Lado m z := by
  constructor
  · rintro (h|h)
    · exact ⟨z/9,by omega,Or.inl (by omega)⟩
    exact ⟨z/81,by omega,Or.inr (by omega)⟩
  rintro ⟨m,l,h|h⟩ <;> unfold Puerto <;> omega

def Resta (k H : Nat) := ¬Completa k H → ∀ a, Lado k a →
    ¬Apoyada k H a → ∃ i, Puerto k (iterar i a)

theorem cumple {k H : Nat} (h : ∀ m, m<k → Ambos m) (p : Resta k H) : Ambos k := by
  by_cases e : Completa k H
  · exact InduccionVecinas.paso h (cubierta e)
  have f (a : Nat) (l : Lado k a) : Llega a := by
    by_cases u : Apoyada k H a
    · exact usar h u
    obtain ⟨i,w⟩ := p e a l u
    obtain ⟨m,b,v⟩ := equivale.mp w
    apply (mismo_fin (show Junta a (iterar i a) from ⟨i,0,rfl⟩)).mpr
    rcases v with v|v
    · rw [v]; exact (h m b).1
    rw [v]; exact (h m b).2
  exact ⟨f _ (Or.inl rfl),f _ (Or.inr rfl)⟩

theorem reduccion (H : Nat → Nat) : UnaClase.Todas ↔ ∀ k, 0<k → Resta k (H k) := by
  constructor
  · intro t k g _ a l _
    have u : 0<a := by unfold Lado at l; omega
    obtain ⟨i,e⟩ := t a u
    refine ⟨i+1,?_⟩
    rw [sumar,e,show iterar 1 1=2 by decide]
    exact equivale.mpr ⟨0,g,Or.inl rfl⟩
  intro r
  have total (k : Nat) : Ambos k := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases e : k=0
      · subst k; exact ⟨⟨1,by decide⟩,⟨6,by decide⟩⟩
      exact cumple ih (r k (by omega))
  exact (cierre completa).mpr (fun k => Or.inl (juntar (total k)))

#print axioms equivale
#print axioms cumple
#print axioms reduccion
end PuertosHuella
