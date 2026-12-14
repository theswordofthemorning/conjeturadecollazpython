/- Desde t se omiten las primeras d entradas. La primera discrepancia
   posterior (o n) es la siguiente coordenada. -/
import PrefijosSeparados
import GirosPropios
namespace Camaleonas.Subespacios
open Salidas Finset
variable {x y t n d : ℕ} {s : Finset ℕ}

def Distinta (x y t : ℕ) := iterar t x%2≠iterar t y%2

inductive Muestra (x y n d : ℕ) : ℕ → Finset ℕ → Prop
  | fin {t : ℕ} (ht : t≤n) (hc : n<t+d) : Muestra x y n d t ∅
  | paso {t u : ℕ} {s : Finset ℕ} (hu : t+d≤u) (hl : u≤n) (hh : u=n ∨ Distinta x y u)
      (hv : ∀ v, t+d≤v → v<u → ¬ Distinta x y v) (hs : Muestra x y n d u s) :
      Muestra x y n d t (insert u s)

theorem construir (x y : ℕ) {t : ℕ} (hd : 0<d) (ht : t≤n) :
    ∃ s, Muestra x y n d t s := by
  classical
  by_cases hc : n<t+d
  · exact ⟨∅,.fin ht hc⟩
  have he : ∃ u, t+d≤u ∧ (u=n ∨ Distinta x y u) := ⟨n,by omega,.inl rfl⟩
  let u := Nat.find he
  have hu : t+d≤u ∧ (u=n ∨ Distinta x y u) := Nat.find_spec he
  have hl : u≤n := Nat.find_min' he ⟨by omega,.inl rfl⟩
  have htu := hu.1
  obtain ⟨s,hs⟩ := construir x y hd hl
  exact ⟨insert u s,.paso htu hl hu.2
    (fun v h h' hv => Nat.find_min he h' ⟨h,.inr hv⟩) hs⟩
termination_by n-t
decreasing_by omega

theorem posiciones (hs : Muestra x y n d t s) :
    ∀ u ∈ s, t+d≤u ∧ u≤n ∧ (u=n ∨ Distinta x y u) := by
  induction hs with
  | fin => simp
  | paso hu hl hh _ _ ih =>
    intro u h
    rcases mem_insert.mp h with rfl|h
    · exact ⟨hu,hl,hh⟩
    obtain ⟨ha,hb⟩ := ih u h
    exact ⟨by omega,hb⟩

theorem separacion (hs : Muestra x y n d t s) :
    ∀ u ∈ s, ∀ v ∈ s, u<v → u+d≤v := by
  induction hs with
  | fin => simp
  | paso _ _ _ _ hr ih =>
    intro u hu v hv h
    rcases mem_insert.mp hu with rfl|h1 <;> rcases mem_insert.mp hv with rfl|h2
    · omega
    · exact (posiciones hr _ h2).1
    · have := (posiciones hr _ h1).1; omega
    · exact ih u h1 v h2 h

theorem cantidad (hs : Muestra x y n d t s) :
    s.card≤desacuerdos n x y+1 := by
  classical
  let w := (range n).filter fun u => iterar u x%2≠iterar u y%2
  have hw : w.card=desacuerdos n x y := by
    rw [cantidad_desacuerdos]
    simp [w,Finset.card_filter,ite_not]
  have hsub : s⊆insert n w := by
    intro u hu
    obtain ⟨_,hl,hh⟩ := posiciones hs u hu
    apply mem_insert.mpr
    rcases hh with h|h
    · exact .inl h
    by_cases he : u=n
    · exact .inl he
    exact .inr (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
  exact (card_le_card hsub).trans ((card_insert_le n w).trans (by rw [hw]))

#print axioms construir
#print axioms posiciones
#print axioms separacion
#print axioms cantidad
end Camaleonas.Subespacios
