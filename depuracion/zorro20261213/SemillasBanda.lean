/- Dos antepasadas impares distintas con sucesor impar prescrito.
   El último salto coloca una por cada sucesor en la misma banda. -/
import IndiceOnce

namespace IndiceOnce.Semillas
open Salidas Copa Banda
set_option maxHeartbeats 2000000

def Apta (y : Nat) := 0<y ∧ y%2=1 ∧ y%3≠0
def Previa (y u : Nat) := u%2=1 ∧ ∃ k, 3*u+1=2^(k+1)*y
def Hija (y u : Nat) := Previa y u ∧ Apta u ∧ 3*u≤64*y

theorem unico {x y u : Nat} (px : Apta x) (py : Apta y)
    (a : Previa x u) (b : Previa y u) : x=y := by
  obtain ⟨_,i,h⟩ := a
  obtain ⟨_,j,d⟩ := b
  have aux (s t p q : Nat) (e : 2^s*p=2^t*q) (o : p%2=1) : t≤s := by
    apply Nat.le_of_not_gt
    intro z
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show s+1≤t by omega)
    rw [ha,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc] at e
    have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) e
    omega
  have e := h.symm.trans d
  have x1 := aux _ _ _ _ e px.2.1
  have y1 := aux _ _ _ _ e.symm py.2.1
  rw [show i=j by omega] at e
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) e

theorem igual {y u : Nat} (a : Previa y u) : Llega u ↔ Llega y := by
  obtain ⟨o,k,e⟩ := a
  have h : T u=2^k*y := by
    apply paso
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    exact Or.inr ⟨o,e⟩
  have g := avanza (2^k*y) k
  rw [dobles] at g
  rw [←un_paso u,h,g]

theorem dos {y : Nat} (p : Apta y) :
    ∃ u v, Hija y u ∧ Hija y v ∧ u≠v ∧ 3*u≤16*y := by
  obtain ⟨_,_,r⟩ := p
  have casos : y%9=1 ∨ y%9=2 ∨ y%9=4 ∨ y%9=5 ∨ y%9=7 ∨ y%9=8 := by omega
  rcases casos with h|h|h|h|h|h
  · refine ⟨(4*y-1)/3,(16*y-1)/3,⟨⟨?_,1,?_⟩,?_,?_⟩,⟨⟨?_,3,?_⟩,?_,?_⟩,?_,?_⟩ <;>
      (try unfold Apta) <;> omega
  · refine ⟨(2*y-1)/3,(8*y-1)/3,⟨⟨?_,0,?_⟩,?_,?_⟩,⟨⟨?_,2,?_⟩,?_,?_⟩,?_,?_⟩ <;>
      (try unfold Apta) <;> omega
  · refine ⟨(4*y-1)/3,(64*y-1)/3,⟨⟨?_,1,?_⟩,?_,?_⟩,⟨⟨?_,5,?_⟩,?_,?_⟩,?_,?_⟩ <;>
      (try unfold Apta) <;> omega
  · refine ⟨(8*y-1)/3,(32*y-1)/3,⟨⟨?_,2,?_⟩,?_,?_⟩,⟨⟨?_,4,?_⟩,?_,?_⟩,?_,?_⟩ <;>
      (try unfold Apta) <;> omega
  · refine ⟨(16*y-1)/3,(64*y-1)/3,⟨⟨?_,3,?_⟩,?_,?_⟩,⟨⟨?_,5,?_⟩,?_,?_⟩,?_,?_⟩ <;>
      (try unfold Apta) <;> omega
  · refine ⟨(2*y-1)/3,(32*y-1)/3,⟨⟨?_,0,?_⟩,?_,?_⟩,⟨⟨?_,4,?_⟩,?_,?_⟩,?_,?_⟩ <;>
      (try unfold Apta) <;> omega

theorem crece {y u : Nat} (h : Previa y u) : Previa y (4*u+1) := by
  obtain ⟨_,k,e⟩ := h
  refine ⟨by omega,k+2,?_⟩
  rw [show k+2+1=2+(k+1) by omega,Nat.pow_add,Nat.mul_assoc,←e]
  omega

theorem situar {y X : Nat} (p : Apta y) (l : y≤X) :
    ∃ n, X≤n ∧ n<4*X ∧ Previa y (2*n-1) := by
  have base : ∃ u, Previa y u ∧ u+1≤2*X := by
    obtain ⟨_,_,e⟩ := p
    rcases (show y%3=1 ∨ y%3=2 by omega) with r|r
    · refine ⟨(4*y-1)/3, ⟨by omega,1,by omega⟩,by omega⟩
    · refine ⟨(2*y-1)/3, ⟨by omega,0,by omega⟩,by omega⟩
  obtain ⟨u,hu,b⟩ := base
  suffices ∀ t v, Previa y v → v<8*X-1 → 2*X≤v+1+t →
      ∃ n, X≤n ∧ n<4*X ∧ Previa y (2*n-1) by
    exact this (2*X) u hu (by omega) (by omega)
  intro t
  induction t with
  | zero =>
    intro v hv g z
    have := hv.1
    exact ⟨(v+1)/2,by omega,by omega,by rwa [show 2*((v+1)/2)-1=v by omega]⟩
  | succ t ih =>
    intro v hv g z
    by_cases f : 2*X≤v+1
    · have := hv.1
      exact ⟨(v+1)/2,by omega,by omega,by rwa [show 2*((v+1)/2)-1=v by omega]⟩
    exact ih _ (crece hv) (by omega) (by omega)

#print axioms unico
#print axioms dos
#print axioms igual
#print axioms situar
end IndiceOnce.Semillas
