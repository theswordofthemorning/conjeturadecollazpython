import RestoElegido
import AjusteTrit

/-!
  Un sumando opcional coprimo aumenta en uno o más el soporte.
  No hay hipótesis de primalidad sobre el módulo auxiliar.
-/
namespace Destino
open Finset CollatzLocal Narrow Compact Fold Fold.Header FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
variable {x y z u v a b c d i j k m t s r D R P B N M : ℕ}
variable {L Q e h : ℕ}
variable {S U : Finset ℕ}

theorem vuelta_entera (hm : 0<m) (hb : Nat.Coprime b m)
    (hh : U⊆range m) (hn : U.Nonempty)
    (h : ∀ x∈U, (x+b)%m∈U) : m≤U.card := by
  obtain ⟨x,hx⟩ := hn
  have ht (i : ℕ) : (b*i+x)%m∈U := by
    induction i with
    | zero => simpa only [mul_zero,zero_add,Nat.mod_eq_of_lt (mem_range.mp (hh hx))] using hx
    | succ i ih =>
      have he : (b*i+x)%m+b ≡ b*(i+1)+x [MOD m] := by
        rw [Nat.mul_succ,Nat.add_right_comm (b*i)]
        exact (Nat.mod_modEq ..).add_right _
      rw [←show ((b*i+x)%m+b)%m=(b*(i+1)+x)%m from he]
      exact h _ ih
  rw [←card_range m]
  apply card_le_card
  intro y hy
  obtain ⟨i,hi⟩ := lineal hm hb x y
  have he : (b*i+x)%m=y := (show (b*i+x)%m=y%m from hi).trans
    (Nat.mod_eq_of_lt (mem_range.mp hy))
  exact he ▸ ht i

theorem crece (hm : 0<m) (hb : Nat.Coprime b m)
    (hs : S⊆range m) (hu : U⊆range m) (hn : S.Nonempty)
    (h : ∀ x∈S, (x+b)%m∈U ∧ (x+2*b)%m∈U) : S.card+1≤U.card ∨ m≤U.card := by
  by_cases ha : S.card<U.card
  · exact .inl ha
  let f := fun x : ℕ => (x+b)%m
  have he : S.image f=U := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun x hx => (h x hx).1
    rw [card_image_of_injOn]
    · exact le_of_not_gt ha
    intro x hx y hy he
    have hc : x+b ≡ y+b [MOD m] := he
    exact (Nat.ModEq.add_right_cancel' b hc).eq_of_lt_of_lt
      (mem_range.mp (hs hx)) (mem_range.mp (hs hy))
  right
  apply vuelta_entera hm hb hu (he ▸ hn.image f)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (he.symm ▸ hx)
  have hc : f y + b ≡ y+2*b [MOD m] := by
    rw [two_mul,← Nat.add_assoc]
    exact (Nat.mod_modEq ..).add_right _
  rw [show (f y+b)%m=(y+2*b)%m from hc]
  exact (h y hy).2

#print axioms vuelta_entera
#print axioms crece
end
end Destino
