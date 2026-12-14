/- Se retira el extremo final de h entradas de cada pieza de período
   pequeño. Las piezas de período grande se dejan completas en el hueco. -/
import PalabrasLocales
namespace Camaleonas.Repeticiones
open Salidas Intervalos Huecos Finset
open scoped Classical

def activo (b K : ℕ) (p : Parte) (t : ℕ) :=
  K*p.h≤b+p.a ∧ p.a≤t ∧ t+p.h<p.a+p.l

noncomputable def codigo (S : Finset Parte) (b K t : ℕ) :=
  ∑ p ∈ S, if activo b K p t then p.h else 0

variable {b K n t x : ℕ} {p : Parte} {S : Finset Parte}

theorem propio (hl : Lectura x n S) (hp : p ∈ S) (ht : dentro p t) :
    codigo S b K t = if activo b K p t then p.h else 0 := by
  unfold codigo
  apply sum_eq_single_of_mem p hp
  intro q hq hd
  apply if_neg
  intro he
  exact hd (unica_parte hl hq ⟨he.2.1,by have := he.2.2; omega⟩ hp ht)

theorem valido (hl : Lectura x n S) (ha : Abierta x S) (b K : ℕ) :
    Local x n b K (codigo S b K) := by
  intro t ht
  obtain ⟨p,⟨hp,hu⟩,_⟩ := hl.unica t ht
  rw [propio hl hp hu]
  split
  · rename_i hv
    obtain ⟨h1,h2,h3⟩ := hv
    exact ⟨by omega,fun _ => limpia (hl.palabras p hp) (ha p hp) h2 h3⟩
  · simp

theorem bordes (S : Finset Parte) (b K n : ℕ) :
    cortes n (codigo S b K)≤2*S.card := by
  let c := codigo S b K
  let I := (range n).filter fun i => c i≠c (i+1)
  let A := S.image (fun p => p.a-1)
  let D := S.image (fun p => p.a+p.l-p.h-1)
  have hi : I.card=cortes n (codigo S b K) := by
    simp [cortes,cambio,I,c,card_filter,ite_not]
  have hv : I⊆A ∪ D := by
    intro i hh
    have hd := (mem_filter.mp hh).2
    by_contra h
    apply hd
    unfold c codigo
    refine sum_congr rfl ?_
    intro p hp
    have ha : i≠p.a-1 := fun he => h (mem_union.mpr (.inl (mem_image.mpr ⟨p,hp,he.symm⟩)))
    have hd' : i≠p.a+p.l-p.h-1 :=
      fun he => h (mem_union.mpr (.inr (mem_image.mpr ⟨p,hp,he.symm⟩)))
    have hu : activo b K p i ↔ activo b K p (i+1) := by unfold activo; omega
    simp [hu]
  rw [←hi,two_mul]
  exact (card_le_card hv).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

#print axioms propio
#print axioms valido
#print axioms bordes
end Camaleonas.Repeticiones
