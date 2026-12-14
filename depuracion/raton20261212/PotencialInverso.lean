/- En el árbol inverso de una unidad módulo tres se puede mantener un coste acotado. -/
import CuatroNiveles

namespace PotencialInverso
open Salidas TresUnos

def tabla : List Nat :=
  [0, 6, 4, 0, 7, 4, 0, 8, 5, 0, 2, 6, 0, 3, 6, 0, 10, 3,
   0, 7, 0, 0, 5, 10, 0, 11, 1, 0, 4, 4, 0, 8, 8, 0, 10, 7,
   0, 5, 5, 0, 4, 6, 0, 10, 3, 0, 8, 4, 0, 6, 9, 0, 10, 5,
   0, 8, 2, 0, 10, 4, 0, 10, 6, 0, 6, 7, 0, 4, 8, 0, 9, 1,
   0, 9, 3, 0, 3, 11, 0, 13, 2, 0, 4, 5, 0, 7, 8, 0, 9, 4,
   0, 3, 6, 0, 2, 7, 0, 10, 4, 0, 7, 4, 0, 2, 8, 0, 10, 0,
   0, 5, 6, 0, 9, 8, 0, 11, 8, 0, 2, 4, 0, 2, 8, 0, 6, 2,
   0, 8, 4, 0, 5, 9, 0, 12, 2, 0, 6, 3, 0, 9, 7, 0, 8, 4,
   0, 6, 7, 0, 7, 10, 0, 6, 1, 0, 9, 2, 0, 3, 11, 0, 13, 0,
   0, 7, 2, 0, 6, 5, 0, 9, 5, 0, 6, 4, 0, 2, 7, 0, 10, 2,
   0, 6, 1, 0, 4, 10, 0, 11, 0, 0, 5, 5, 0, 6, 8, 0, 12, 6,
   0, 4, 5, 0, 2, 9, 0, 7, 0, 0, 6, 4, 0, 4, 8, 0, 12, 4,
   0, 7, 3, 0, 8, 6, 0, 11, 7, 0, 6, 6, 0, 6, 9, 0, 8, 0,
   0, 8, 0, 0, 2, 10, 0, 12, 0]

def P (x : Nat) := (tabla[x%243]?).getD 0

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem tabla_valida : ∀ i : Fin 729, i.val % 3 ≠ 0 →
    P i.val ≤ 13 ∧ (2 + P (2*i.val) ≤ P i.val ∨
      (i.val%3=2 ∧ (2*i.val-1)/3%3≠0 ∧ 2+P ((2*i.val-1)/3) ≤ 5+P i.val)) := by
  decide +kernel

theorem periodo {x y : Nat} (h : x%243=y%243) : P x = P y := by
  unfold P
  rw [h]

theorem previo {x : Nat} (hx : x%3≠0) :
    P x ≤ 13 ∧ ∃ y, y%3≠0 ∧ T y=x ∧ 2+P y ≤ 5*(y%2)+P x := by
  let r := x%729
  have hr : r<729 := Nat.mod_lt _ (by decide)
  have hr' : r%3≠0 := by unfold r; omega
  have hx' : P r=P x := periodo (by unfold r; omega)
  have he : P (2*r)=P (2*x) := periodo (by unfold r; omega)
  have hq : (2*x-1)/3 = (2*r-1)/3 + 243*(2*(x/729)) := by unfold r; omega
  have ho : P ((2*r-1)/3)=P ((2*x-1)/3) := periodo (by rw [hq,Nat.add_mul_mod_self_left])
  have hs : P r ≤ 13 ∧ (2 + P (2*r) ≤ P r ∨
      (r%3=2 ∧ (2*r-1)/3%3≠0 ∧ 2+P ((2*r-1)/3) ≤ 5+P r)) :=
    tabla_valida ⟨r,hr⟩ hr'
  rw [hx',he,ho] at hs
  refine ⟨hs.1,?_⟩
  rcases hs.2 with h|⟨h₁,h₂,h₃⟩
  · exact ⟨2*x, by omega, paso x (Or.inl rfl), by omega⟩
  · unfold r at h₁ h₂
    exact ⟨(2*x-1)/3, by omega, paso x (Or.inr ⟨by omega,by omega⟩), by omega⟩

theorem prolongar {x : Nat} (hx : x%3≠0) (d : Nat) :
    ∃ y, y%3≠0 ∧ iterar d y=x ∧ 2*d+P y ≤ 5*peso d y+P x := by
  induction d with
  | zero => exact ⟨x, hx, rfl, by simp [peso]⟩
  | succ d ih =>
    obtain ⟨y,hy,he,hp⟩ := ih
    obtain ⟨z,hz,ht,hs⟩ := (previo hy).2
    exact ⟨z,hz,by rw [iterar,ht,he],by rw [peso,ht]; omega⟩

#print axioms prolongar
#print axioms tabla_valida
#print axioms previo
end PotencialInverso
