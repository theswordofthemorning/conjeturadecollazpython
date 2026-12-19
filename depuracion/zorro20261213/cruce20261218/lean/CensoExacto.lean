import PadresCompletos

/-! Conteo exacto de los candidatos en periodos enteros del parámetro.
    El último periodo de cada padre incluye el tramo que rebasa la altura. -/
namespace Raices
open Finset IgualdadIdentitaria

theorem resto_inicio {r : ℕ} (hr : r ∈ padres) (t : ℕ) :
    Cota.inicio r t % MF = r := by
  change (r + MF*t) % MF = r
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (en_rango hr).2]

theorem igual (n : ℕ) : #(lista n) = limiteLista n := by
  let U (r : ℕ) := (ramas r n).image (Cota.inicio r)
  have hd : Set.PairwiseDisjoint (padres : Set ℕ) U := by
    intro r hr a ha hne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,hi⟩ := mem_image.mp hx
    obtain ⟨j,_,hj⟩ := mem_image.mp hy
    have hi' := resto_inicio hr i
    have hj' := resto_inicio ha j
    rw [hi] at hi'
    rw [hj] at hj'
    exact hne (hi'.symm.trans hj')
  have he : 1 ∉ padres.biUnion U := by
    intro h
    obtain ⟨r,hr,hx⟩ := mem_biUnion.mp h
    obtain ⟨t,_,ht⟩ := mem_image.mp hx
    have := (en_rango hr).1
    unfold Cota.inicio at ht
    omega
  rw [lista]
  change #(insert 1 (padres.biUnion U)) = _
  rw [card_insert_of_notMem he, card_biUnion hd, Nat.add_comm, ← suma_padres n distintos]
  refine congrArg (1 + ·) (sum_congr rfl ?_)
  intro r _
  have hi : Function.Injective (Cota.inicio r) := by
    intro a b h
    unfold Cota.inicio at h
    omega
  exact (card_image_of_injective _ hi).trans (por_padre r n)

#print axioms resto_inicio
#print axioms igual
end Raices
