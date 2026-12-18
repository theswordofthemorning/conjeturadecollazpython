/- Cota independiente de la franja para caminos hacia un elegido menor. -/
import InduccionImpares
namespace RadioEnlaces
open Salidas VecinasPrefijo TerminalesHuella IndiceTerminal InduccionImpares

theorem bajo {s p : Nat} (u : 0<s) (t : Terminal s) (h : s ≤ 3*p) :
    ∃ v, Elegido v ∧ v < 2*p+1 ∧ Hoja (origen v) s := by
  obtain ⟨l,r⟩ := IndiceTerminal.existe u t
  have e := r.2.2
  have c : l=0 ∨ Clases l := by
    by_cases g : s=1
    · exact Or.inl (by omega)
    exact Or.inr ((dominio _).mp ⟨s,by omega,r⟩)
  refine ⟨codigo l,(clasificacion _).mpr ⟨l,c,rfl⟩,?_,?_⟩
  · unfold codigo
    split <;> omega
  rw [valor]
  exact IndiceTerminal.contiene r

theorem recorte {x y p n : Nat} (g : 0<x) (q : Camino x n y) (h : y ≤ 3*p) :
    ∃ s v, Hoja x s ∧ Elegido v ∧ v < 2*p+1 ∧ Hoja (origen v) s := by
  have gy := (cota g q).1
  obtain ⟨s,⟨k,r⟩,t⟩ := hay gy
  have z : s ≤ y := by
    clear q h t
    induction r with
    | fin => exact Nat.le_refl _
    | paso d _ ih =>
      obtain ⟨a,b,_⟩ := menor gy d
      exact Nat.le_trans (ih a) (Nat.le_of_lt b)
  obtain ⟨v,l⟩ := bajo (cota gy r).1 t (Nat.le_trans z h)
  exact ⟨s,v,⟨unir ⟨n,q⟩ ⟨k,r⟩,t⟩,l⟩

theorem catorce {x s p n : Nat} (hp : 0<p) (g : 0<x) (u : x-1 ≤ 162*p)
    (q : Camino x n s) (h : 3*p < s) : n < 14 := by
  apply Classical.byContradiction
  intro f
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 14 ≤ n by omega)
  have r := (cota g q).2.2
  rw [Nat.pow_add,Nat.pow_add] at r
  have l := Nat.pow_le_pow_left (show 3 ≤ 4 by decide) j
  have b := Nat.mul_le_mul_right (s-1) (Nat.mul_le_mul_left (4^14) l)
  have e := Nat.le_trans b r
  rw [Nat.mul_comm (4^14),Nat.mul_comm (3^14),Nat.mul_assoc,Nat.mul_assoc] at e
  have := Nat.le_of_mul_le_mul_left e (by exact Nat.pow_pos (by decide))
  omega

theorem profundidad {p x s n : Nat} (g : 0<x) (u : x+1 ≤ 162*p)
    (j : Nat) (q : Camino (iterar j x) n s) (h : 3*p < s) :
    n < 14+2*j := by
  -- Separamos la estimación de crecimiento de la de contracción.
  have paso : ∀ (a : Nat), 2*(T a+1) ≤ 3*(a+1) := by
    intro a
    unfold T
    split <;> omega
  have crecer : ∀ i a : Nat, 4^(2*i)*(a+1) ≥ 3^(2*i)*(iterar i a+1) := by
    intro i
    induction i with
    | zero => intro a; simp [iterar]
    | succ i ih =>
      intro a
      rw [abrir, Nat.mul_succ 2 i, Nat.pow_add, Nat.pow_add]
      have c := Nat.mul_le_mul_left (4^(2*i)) (show 9*(T a+1) ≤ 16*(a+1) by
        have := paso a
        omega)
      rw [Nat.mul_assoc, Nat.mul_assoc]
      apply Nat.le_trans _ c
      rw [Nat.mul_left_comm _ 9, Nat.mul_left_comm _ 9]
      exact Nat.mul_le_mul_left 9 (ih (T a))
  apply Classical.byContradiction
  intro f
  obtain ⟨j',e⟩ := Nat.exists_eq_add_of_le (show 2*j ≤ n by omega)
  rw [e] at q
  have cortar : ∀ {a k b : Nat}, Camino a (k+j') b →
      ∃ z, Camino a k z ∧ Camino z j' b := by
    intro a k b r
    induction k generalizing a with
    | zero => rw [Nat.zero_add] at r; exact ⟨a,.fin a,r⟩
    | succ k ih =>
      rw [Nat.succ_add] at r
      cases r with
      | paso d r =>
        obtain ⟨z,l,m⟩ := ih r
        exact ⟨z,.paso d l,m⟩
  obtain ⟨z,l,m⟩ := cortar q
  obtain ⟨gz,_,c⟩ := cota (positivo g j) l
  have r := Nat.le_trans c (Nat.le_trans
    (Nat.mul_le_mul_left (3^(2*j)) (show iterar j x-1 ≤ iterar j x+1 by omega))
    (crecer j x))
  have zs := Nat.le_of_mul_le_mul_left r (by exact Nat.pow_pos (by decide))
  have f' := Nat.le_trans zs u
  have := catorce (by omega) gz f' m h
  omega

theorem franja {p L k : Nat} (h : k < L) (r : L ≤ 2*p) :
    9*k+2+1 ≤ 162*p ∧ 81*k+20+1 ≤ 162*p := by omega

theorem producto {x y z a b : Nat} (e : z+1=(x+1)*(y+1))
    (u : FinImpar x a) (v : FinImpar y b) : FinImpar z (a*b) := by
  obtain ⟨i,c,j,o,rfl⟩ := u
  obtain ⟨k,d,l,q,rfl⟩ := v
  refine ⟨i+k,c*d,?_,?_,?_⟩
  · rw [e,j,l,Nat.pow_add,Nat.mul_mul_mul_comm]
  · rw [Nat.mul_mod,o,q]
  · rw [Nat.pow_add,Nat.mul_mul_mul_comm]

#print axioms franja
#print axioms producto
#print axioms recorte
#print axioms profundidad
end RadioEnlaces
