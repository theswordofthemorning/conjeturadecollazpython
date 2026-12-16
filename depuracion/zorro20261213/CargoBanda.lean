/- El mismo extremo b y la misma profundidad i admiten como máximo tres
   índices iniciales. Basta añadir j módulo tres para recuperarlo. -/
import CambiosBanda
namespace IndiceOnce.Cambios
set_option maxHeartbeats 1100000

theorem orden {Y j k a c : Nat} (hy : 0<Y) (u : W Y a) (v : W Y c)
    (e : 2^j*a=2^k*c) : k<j+3 := by
  apply Nat.lt_of_not_ge
  intro h
  have p := Nat.mul_le_mul_right c (Nat.pow_le_pow_right (n:=2) (by decide) h)
  rw [Nat.pow_add,Nat.mul_assoc,←e] at p
  have := Nat.le_of_mul_le_mul_left p (Nat.two_pow_pos j)
  unfold W at *
  omega

theorem recupera {Y i b a c j k : Nat} (hy : 0<Y) (u : W Y a) (v : W Y c)
    (p : 3^i*b=2^j*a) (q : 3^i*b=2^k*c) (r : j%3=k%3) : a=c := by
  have e := p.symm.trans q
  have := orden hy u v e
  have := orden hy v u e.symm
  rw [show k=j by omega] at e
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) e

theorem unidadCinco {a z : Nat} (c : Cerca a z) :
    a=z ∨ a=(3*z)/4 ∨ a=(3*z-3)/2 ∨ a=z-1 ∨ a=z-2 := by
  unfold Cerca at c
  omega

theorem testigo {Y a : Nat} (hy : 0<Y) (u : W Y a) (h : ¬D a) :
    ∃ i b r, 3^i≤144*Y ∧ W Y b ∧ Final Y b ∧ r<3 ∧ (∃ j, j%3=r ∧ 3^i*b=2^j*a) ∧
      ∀ c, W Y c → (∃ k, k%3=r ∧ 3^i*b=2^k*c) → c=a := by
  obtain ⟨b,i,j,t,w,e,l⟩ := carga hy a u h
  refine ⟨i,b,j%3,l,w,t,by omega,⟨j,rfl,e⟩,?_⟩
  rintro c v ⟨k,r,f⟩
  exact recupera hy v u f e r

#print axioms recupera
#print axioms unidadCinco
#print axioms testigo
end IndiceOnce.Cambios
