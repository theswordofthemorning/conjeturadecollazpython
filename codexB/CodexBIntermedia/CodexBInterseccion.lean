import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/- Codex B. Dos tests binarios y tres clases disjuntas de columnas.
   En "ambas" debe quedar el mismo signo disponible en los dos tests.
   Los tamaños son cotas, no se supone independencia entre tests. -/
namespace CodexBInterseccion
open Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β]

def comunes (A B : Finset α) := A ∩ B

theorem una (A B : Finset α) : (comunes A B).card ≤ min A.card B.card := by
  exact le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)

def ambas (L R S T : Finset α) := comunes L S ∪ comunes R T

theorem dos (L R S T : Finset α) :
    (ambas L R S T).card ≤
    min (min (L ∪ R).card (S ∪ T).card)
      (min L.card S.card + min R.card T.card) := by
  have h : ambas L R S T ⊆ comunes (L ∪ R) (S ∪ T) := by
    intro t
    simp only [ambas,comunes,mem_union,mem_inter]
    rintro (⟨x,y⟩|⟨x,y⟩)
    · exact ⟨Or.inl x,Or.inl y⟩
    · exact ⟨Or.inr x,Or.inr y⟩
  refine le_min ((card_le_card h).trans (una _ _)) ?_
  exact (card_union_le _ _).trans (Nat.add_le_add (una _ _) (una _ _))

theorem mixto (L R S T : Finset α) (I D E : Finset β) (X : Finset (α × β))
    (h : X ⊆ (comunes L S ×ˢ I) ∪ (comunes R T ×ˢ D) ∪ (ambas L R S T ×ˢ E)) :
    X.card ≤ min L.card S.card * I.card + min R.card T.card * D.card +
      min (min (L ∪ R).card (S ∪ T).card)
        (min L.card S.card + min R.card T.card) * E.card := by
  apply le_trans (card_le_card h)
  apply le_trans (card_union_le _ _)
  apply Nat.add_le_add
  · apply le_trans (card_union_le _ _)
    rw [card_product,card_product]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (una L S)) (Nat.mul_le_mul_right _ (una R T))
  · rw [card_product]
    exact Nat.mul_le_mul_right _ (dos _ _ _ _)

theorem dosPiezas {a b c d : ℕ} :
    min a b + min c d ≤ min (a+c) (b+d) := by omega

#print axioms una
#print axioms dos
#print axioms mixto
#print axioms dosPiezas
end CodexBInterseccion
