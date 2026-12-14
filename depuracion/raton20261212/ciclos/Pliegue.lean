/- Si hay pocos desacuerdos y un plazo desde cada columna baja,
   las columnas de una misma marca se concentran en B posiciones. -/
import PlazoDesacuerdos
namespace Camaleonas

def marcaDe (p k d : Nat) := if d≤k-1-p then d else d-p

structure Pliegue (l x y B k p : Nat) (baja : Nat → Prop) : Prop where
  origen : baja 0
  indice : ∀ {i}, baja i → i<l
  pocos : desacuerdos l x y≤k
  plazos : p≠0 → k≤2*p ∧ p<k ∧
    plazoD B p+plazoD B (k/2)<l ∧ plazoD B p+2*plazoD B (k-1-p)<l
  tramo : ∀ {i j s}, baja i → i≤j → j≤l →
    desacuerdos j x y≤desacuerdos i x y+s → j-i<plazoD B s

variable {l x y i j B k p : Nat} {baja : Nat → Prop}

theorem Pliegue.extremos (h : Pliegue l x y B k p baja) (hi : baja i) (hp : p≠0) :
    desacuerdos i x y≤k-1-p ∨ p<desacuerdos i x y := by
  have ht := h.plazos hp
  have hj := Nat.le_of_lt (h.indice hi)
  have hd := h.pocos
  apply Classical.byContradiction
  intro hh
  by_cases hv : desacuerdos i x y≤k/2
  · have ha := h.tramo (s:=k/2) h.origen (by omega) hj (by omega)
    have hb := h.tramo (s:=p) hi hj (Nat.le_refl _) (by omega)
    omega
  have ha := h.tramo (s:=p) h.origen (by omega) hj (by omega)
  have hb := h.tramo (s:=k/2) hi hj (Nat.le_refl _) (by omega)
  omega

theorem Pliegue.etiqueta (h : Pliegue l x y B k p baja) (hi : baja i) :
    marcaDe p k (desacuerdos i x y) < k+1-p := by
  have ht := desacuerdos_suma i (l-i) x y
  rw [Nat.add_sub_of_le (Nat.le_of_lt (h.indice hi))] at ht
  have hd := h.pocos
  unfold marcaDe
  by_cases hp : p=0
  · split <;> omega
  have := h.plazos hp
  split <;> omega

theorem Pliegue.igual (h : Pliegue l x y B k p baja) (hi : baja i)
    (hj : baja j) (hij : i≤j)
    (he : marcaDe p k (desacuerdos i x y)=marcaDe p k (desacuerdos j x y)) :
    j < i+B := by
  have hd := h.pocos
  have ht := desacuerdos_suma i (j-i) x y
  rw [Nat.add_sub_of_le hij] at ht
  have hi' := Nat.le_of_lt (h.indice hi)
  have hj' := Nat.le_of_lt (h.indice hj)
  have hs : desacuerdos j x y=desacuerdos i x y := by
    unfold marcaDe at he
    by_cases hp : p=0
    · split at he <;> split at he <;> omega
    have hv := h.plazos hp
    have h1 := h.extremos hi hp
    have h2 := h.extremos hj hp
    apply Classical.byContradiction
    intro hg
    have hh : desacuerdos i x y≤k-1-p ∧ p<desacuerdos j x y ∧
        desacuerdos j x y≤desacuerdos i x y+p := by
      split at he <;> split at he <;> omega
    have ha := h.tramo (s:=k-1-p) h.origen (by omega) hi' (by omega)
    have hb := h.tramo (s:=p) hi hij hj' hh.2.2
    have hc := h.tramo (s:=k-1-p) hj hj' (Nat.le_refl _) (by omega)
    omega
  have hw := h.tramo (s:=0) hi hij hj' (Nat.le_of_eq hs)
  rw [plazoD] at hw
  omega
end Camaleonas
