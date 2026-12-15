/- Tritonas. Congruencia que impone un tramo inverso y cota
   cuando el cruce ocurre después del último impar contado. -/
import Std
namespace Tritonas.Cruce

theorem levanta (i : Nat) : ∃ u, 4^(3^i)=1+3^(i+1)*u ∧ u%3=1 := by
  induction i with
  | zero => exact ⟨1,rfl,rfl⟩
  | succ i ih =>
    obtain ⟨u,e,h⟩ := ih
    refine ⟨u*(1+3*(3^i*u)+3*(3^i*u)^2),?_,?_⟩
    · rw [Nat.pow_succ 3 i,Nat.pow_mul,e,Nat.pow_succ 3 i,Nat.pow_succ 3 (i+1)]
      grind
    rw [Nat.mul_mod,h,Nat.one_mul,Nat.mod_mod]
    omega

theorem multiplo (i n : Nat) : ∃ u, 4^(3^i*n)=1+3^(i+1)*u ∧ u%3=n%3 := by
  obtain ⟨v,e,h⟩ := levanta i
  induction n with
  | zero => exact ⟨0,by simp,rfl⟩
  | succ n ih =>
    obtain ⟨u,f,g⟩ := ih
    refine ⟨u+v+3^(i+1)*u*v,?_,?_⟩
    · rw [Nat.mul_succ,Nat.pow_add,f,e]
      grind
    rw [Nat.pow_succ 3 i]
    have a : 3^i*3*u*v=3*(3^i*u*v) := by grind
    rw [a]
    omega

theorem orden {n q : Nat} (h : ∃ u, 4^n=1+3^(q+1)*u) : 3^q ∣ n := by
  induction q with
  | zero => exact Nat.one_dvd n
  | succ q ih =>
    obtain ⟨u,e⟩ := h
    rw [Nat.pow_succ 3 (q+1),Nat.mul_assoc] at e
    obtain ⟨t,l⟩ := ih ⟨3*u,e⟩
    rw [l] at e
    obtain ⟨b,r,g⟩ := multiplo q t
    have w : b=3*u := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide))
      (Nat.add_left_cancel (r.symm.trans e))
    obtain ⟨v,a⟩ := Nat.dvd_of_mod_eq_zero (show t%3=0 by omega)
    exact ⟨v,by rw [l,a,Nat.pow_succ 3 q,Nat.mul_assoc]⟩

theorem unaClase {l s q w A u v n : Nat}
    (h : 3^(q+1)*u+A=2^s*(2^l+w))
    (h' : 3^(q+1)*v+A=2^s*(2^(l+2*n)+w)) : 3^q ∣ n := by
  have e : 3^(q+1)*(v-u)=2^(s+l)*(4^n-1) := by
    rw [Nat.pow_add 2 l,Nat.pow_mul 2,show (2:Nat)^2=4 by decide,
      Nat.mul_add,←Nat.mul_assoc] at h'
    rw [Nat.mul_add] at h
    rw [Nat.mul_sub,Nat.pow_add 2 s,Nat.mul_sub,Nat.mul_one]
    omega
  have cop : (3^(q+1)).Coprime (2^(s+l)) :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  obtain ⟨t,d⟩ := cop.dvd_of_dvd_mul_left (show 3^(q+1) ∣ 2^(s+l)*(4^n-1)
    from ⟨v-u,e.symm⟩)
  have p : 0<4^n := Nat.pow_pos (by decide)
  exact orden ⟨t,by omega⟩

theorem tardio {q s n w A C : Nat}
    (incompleto : 2*A≤2^s*w) (cruce : 2^(s+n)*w<2^n*A+3^q*C)
    (resto : C≤3^n) : 2^(s+n)*w < 2*3^(q+n) := by
  have h := Nat.mul_le_mul_left (2^n) incompleto
  have g := Nat.mul_le_mul_left (3^q) resto
  rw [show 2^n*(2*A)=2*(2^n*A) by grind,
      show 2^n*(2^s*w)=2^(s+n)*w by rw [Nat.pow_add]; grind] at h
  rw [Nat.pow_add 3 q]
  omega

#print axioms levanta
#print axioms orden
#print axioms unaClase
#print axioms tardio
end Tritonas.Cruce
