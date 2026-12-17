/- Se ajusta el exponente de 9, manteniendo fijo el multiplicador 17.
   La longitud del intervalo da un control en función de la altura. -/
import RetrasoCodigo
namespace LevantarCola

def A := 9^4*17
def B := 9^18

theorem producto {a b d u v : Nat} (h : a=d*u+1) (g : b=d*v+1) :
    a*b=d*(u+a*v)+1 := by
  rw [Nat.mul_add d, Nat.mul_left_comm d a,g,Nat.mul_add a,Nat.mul_one]
  omega

theorem salto {B : Nat} (s : B%32=17) (j : Nat) :
    ∃ u, B^(2^j)=16*2^j*u+1 ∧ u%2=1 := by
  induction j with
  | zero => exact ⟨B/16,by simp only [Nat.pow_zero,Nat.pow_one]; omega,by omega⟩
  | succ j ih =>
    obtain ⟨u,q,g⟩ := ih
    have a := producto q q
    have p : u+B^(2^j)*u=2*((8*(2^j*u)+1)*u) := by
      rw [show u+B^(2^j)*u=(1+B^(2^j))*u by rw [Nat.add_mul,Nat.one_mul],
        show 1+B^(2^j)=2*(8*(2^j*u)+1) by
        rw [Nat.mul_assoc 16] at q
        omega,Nat.mul_assoc]
    refine ⟨(8*(2^j*u)+1)*u,?_,?_⟩
    · rw [Nat.pow_succ,Nat.pow_mul,Nat.pow_two,a,p]
      ac_rfl
    rw [Nat.mul_mod,g,show (8*(2^j*u)+1)%2=1 by omega]

theorem ampliar {A B : Nat} (o : A%16=1) (s : B%32=17) (c j : Nat) :
    ∃ m u, c≤m ∧ m<c+2^j ∧ A*B^m=16*2^j*u+1 := by
  induction j with
  | zero =>
    have b : A*B^c%16=1 := by
      rw [Nat.mul_mod,Nat.pow_mod,show B%16=1 by omega,Nat.one_pow,o]
    exact ⟨c,A*B^c/16,Nat.le_refl _,by omega,by omega⟩
  | succ j ih =>
    obtain ⟨m,u,h,g,q⟩ := ih
    rw [Nat.pow_succ]
    have f (v : Nat) (e : v%2=0) : 16*2^j*v=16*(2^j*2)*(v/2) := by
      rw [← Nat.mul_assoc 16 (2^j) 2,Nat.mul_assoc _ 2,show 2*(v/2)=v by omega]
    by_cases e : u%2=0
    · exact ⟨m,u/2,h,by omega,by rw [q,f u e]⟩
    obtain ⟨v,w,r⟩ := salto s j
    have b : (A*B^m)%2=1 := by rw [q,Nat.mul_assoc 16]; omega
    have y : (u+A*B^m*v)%2=0 := by
      rw [Nat.add_mod,Nat.mul_mod (A*B^m),b,r,show u%2=1 by omega]
    refine ⟨m+2^j,(u+A*B^m*v)/2,by omega,by omega,?_⟩
    rw [Nat.pow_add,← Nat.mul_assoc A,producto q w,f _ y]

theorem ajustar (j : Nat) : ∃ m u, 2^j≤m ∧ m<17*2^j ∧
    9*(9^(3+18*m)*17)=32*(2^(j+3)*u)+1 := by
  obtain ⟨m,u,h,g,q⟩ := ampliar (A:=A) (B:=B) (by decide +kernel)
    (by decide +kernel) (2^j) (j+4)
  rw [Nat.pow_add 2 j 4] at g
  refine ⟨m,u,h,by omega,?_⟩
  rw [Nat.pow_add 9,Nat.pow_mul]
  change _=32*(2^(j+3)*u)+1
  rw [show 9*(9^3*((9^18)^m)*17)=A*B^m by
        unfold A B
        rw [show 9^4=9*9^3 by decide]
        ac_rfl,q,Nat.pow_succ 2 (j+3)]
  rw [← Nat.mul_assoc 16, Nat.mul_right_comm 16, Nat.mul_assoc 32]

end LevantarCola
#print axioms LevantarCola.salto
#print axioms LevantarCola.ampliar
#print axioms LevantarCola.ajustar
