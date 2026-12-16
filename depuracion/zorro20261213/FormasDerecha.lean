/- Los dos restos realizables con cero o un paso y la exclusión de m=1
   en las demás potencias. -/
import PlazoDerecha

namespace RachaDerecha
open Salidas EntradaMenor

theorem unico {i q : Nat} (g : Molde i q 1) : q=1 := by
  have z := g.1
  unfold Forma at z
  have p : 1≤q := by omega
  have v : 0<2^i*q := Nat.mul_pos (Nat.pow_pos (by decide)) p
  have e := Triangulo.racha i (2^i*q-1) q (by omega)
  have d := g.2 1 (2^i*q-1) (by decide) (by rw [Nat.mul_one,Nat.mul_comm q]; omega)
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (e.symm.trans d)

theorem cero {q m : Nat} (g : Molde 0 q m) : q=1 ∧ m=1 := by
  have f := g.1
  unfold Forma at f
  have d := g.2 1 (q-m) (by decide) (by simp; omega)
  simp only [iterar,Nat.pow_zero,Nat.mul_one] at d
  omega

theorem veinte (i : Nat) : Molde i 1 1 := by
  refine ⟨Or.inl ⟨rfl,rfl⟩,?_⟩
  intro v a _ e
  rw [Nat.one_mul] at e
  exact Triangulo.racha _ _ _ e

theorem sesentaUno (j : Nat) : Molde (j+1) 3 2 := by
  refine ⟨Or.inr (Or.inl ⟨rfl,rfl⟩),?_⟩
  intro v a _ e
  rw [Nat.pow_succ' (m:=2),Nat.mul_assoc 2] at e
  rw [abrir,paso (x:=a) (a/2) (by omega),Nat.pow_succ,Nat.mul_assoc]
  apply Triangulo.racha
  rw [Nat.mul_left_comm]; omega

theorem banda {r i D : Nat} (p : Resto r i D) :
    ∃ w C b, 0<b ∧ iterar D b=C ∧ TresUnos.peso D b=w+r+4 ∧
       20*3^w≤C ∧ C<21*3^w ∧ (w=0 ∨ C+1<21*3^w) ∧ (i=0 → C=20 ∧ w=0) := by
  obtain ⟨w,m,C,b,f,x,g,e,h⟩ := p
  have z := f.1
  unfold Forma at z
  have j : m=1 → 3^w=1 := by intro u; subst m; exact unico f
  have k : 3^w=1 → w=0 := by
    intro u
    apply (Nat.pow_right_inj (by decide : 1<3)).mp
    exact u
  refine ⟨w,C,b,g,e,h,by omega,by omega,by omega,?_⟩
  intro i0
  subst i
  have := cero f
  omega

#print axioms unico
#print axioms cero
#print axioms veinte
#print axioms sesentaUno
#print axioms banda
end RachaDerecha
