/- La unión manda. Los intervalos solapados no se cuentan dos veces.
   Un hueco que toca la ventana [t,t+h] puede comenzar hasta h sitios
   más tarde. -/
import PrecioArmonico
namespace Camaleonas.Huecos
open Salidas Intervalos Finset
open scoped Classical
abbrev Cubierta := Finset (ℕ × ℕ)
variable {J : Cubierta} {n x h : ℕ}

def Toca (J : Cubierta) (h t : ℕ) : Prop := ∃ u ∈ J, u.1≤t+h ∧ t<u.1+u.2
noncomputable def etiqueta (J : Cubierta) (h t : ℕ) := if Toca J h t then 0 else h
noncomputable def sitios (J : Cubierta) (n h : ℕ) := (range n).filter (Toca J h)

theorem fronteras (J : Cubierta) (n h : ℕ) : cortes n (etiqueta J h)≤2*J.card := by
  let S := (range n).filter fun i => etiqueta J h i≠etiqueta J h (i+1)
  have hs : S.card=cortes n (etiqueta J h) := by
    simp [S,cortes,cambio,card_filter,ite_not]
  let A := J.image (fun u => u.1-h-1)
  let B := J.image (fun u => u.1+u.2-1)
  have hu : S⊆A∪B := by
    intro i hi
    have hv := (mem_filter.mp hi).2
    unfold etiqueta at hv
    by_cases ha : Toca J h i
    · have hb : ¬Toca J h (i+1) := fun e => hv (by simp [ha,e])
      obtain ⟨u,h1,h2,h3⟩ := ha
      have ht : ¬(u.1≤ i+1+h ∧ i+1<u.1+u.2) := fun e => hb ⟨u,h1,e⟩
      exact mem_union.mpr (.inr (mem_image.mpr ⟨u,h1,by omega⟩))
    · have hb : Toca J h (i+1) := by by_contra e; simp [ha,e] at hv
      obtain ⟨u,h1,h2,h3⟩ := hb
      have ht : ¬(u.1≤ i+h ∧ i<u.1+u.2) := fun e => ha ⟨u,h1,e⟩
      exact mem_union.mpr (.inl (mem_image.mpr ⟨u,h1,by omega⟩))
  rw [←hs,two_mul]
  exact (card_le_card hu).trans ((card_union_le A B).trans
    (Nat.add_le_add card_image_le card_image_le))

theorem admisible33 (hx : 0<x) (hm : Marcas x n J) :
    Admisible x n 33 (etiqueta J 33) := by
  intro t ht
  unfold etiqueta
  split
  · simp
  · rename_i he
    refine ⟨le_rfl,fun _ hd => ?_⟩
    obtain ⟨i,hi,u,hu,h1,h2⟩ := hm t ht (fun h => obstaculo34 hx h hd)
    exact he ⟨u,hu,by omega,by omega⟩

theorem extra (J : Cubierta) (n h : ℕ) :
    (sitios J n h \ sitios J n 0).card ≤ h*J.card := by
  let f := fun u : ℕ × ℕ => Ico (u.1-h) u.1
  have hv : sitios J n h \ sitios J n 0 ⊆ J.biUnion f := by
    intro t ht
    obtain ⟨ha,hb⟩ := mem_sdiff.mp ht
    obtain ⟨hl,u,hi,h1,h2⟩ := mem_filter.mp ha
    have hu : ¬u.1≤t := fun e => hb (mem_filter.mpr ⟨hl,u,hi,by omega,h2⟩)
    exact mem_biUnion.mpr ⟨u,hi,mem_Ico.mpr ⟨by omega,by omega⟩⟩
  refine (card_le_card hv).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _u ∈ J, h := by
      apply sum_le_sum
      intro i _
      rw [show f i=Ico (i.1-h) i.1 by rfl,Nat.card_Ico]
      omega
    _ = _ := by simp [mul_comm]

theorem area (J : Cubierta) (n h : ℕ) :
    (sitios J n h).card≤(sitios J n 0).card+h*J.card := by
  have hv := card_le_card (show sitios J n h ⊆
    sitios J n 0 ∪ (sitios J n h \ sitios J n 0) from by
      intro i hi
      by_cases hh : i ∈ sitios J n 0
      · exact mem_union.mpr (.inl hh)
      exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hi,hh⟩)))
  exact hv.trans ((card_union_le _ _).trans (Nat.add_le_add_left (extra J n h) _))

#print axioms fronteras
#print axioms admisible33
#print axioms extra
#print axioms area
end Camaleonas.Huecos
