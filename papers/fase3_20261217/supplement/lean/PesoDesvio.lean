/- Las entradas impares necesarias antes del sufijo. -/
import IntervaloVisitantes
import PlazoDerecha
namespace PesoDesvio
open Salidas TresUnos RachaDerecha

theorem altura (n a : Nat) :
    2^(peso n a)*(iterar n a+1)≤3^(peso n a)*(a+1) := by
  induction n generalizing a with
  | zero => simp [iterar,peso]
  | succ n ih =>
    have e := ih (T a)
    rw [abrir,peso]
    rcases Nat.mod_two_eq_zero_or_one a with g|g
    · rw [g,Nat.add_zero]
      have c : T a+1≤a+1 := by unfold T; split <;> omega
      exact Nat.le_trans e (Nat.mul_le_mul_left _ c)
    have c : 2*(T a+1)=3*(a+1) := by unfold T; split <;> omega
    rw [g,Nat.pow_succ',Nat.pow_succ' (m:=3),Nat.mul_assoc,Nat.mul_assoc]
    have f := Nat.mul_le_mul_left 2 e
    rw [Nat.mul_left_comm 2 (3^_),c,Nat.mul_left_comm (3^_) 3] at f
    exact f

theorem completa {a n : Nat} (h : peso n a=n) :
    2^n*(iterar n a+1)=3^n*(a+1) := by
  induction n generalizing a with
  | zero => simp [iterar]
  | succ n ih =>
    rw [peso] at h
    have := IntervaloVisitantes.limite n (T a)
    have c : 2*(T a+1)=3*(a+1) := by unfold T; split <;> omega
    rw [abrir,Nat.pow_succ',Nat.pow_succ' (m:=3),Nat.mul_assoc,Nat.mul_assoc,ih (by omega),
      Nat.mul_left_comm 2 (3^_),c,Nat.mul_left_comm (3^_) 3]

theorem tope {k A n D : Nat} (h : 0<k) (e : Sitio k A)
    (p : 2^D*k<iterar n A+1) :
    2^(peso n A+D)<3^(peso n A)*81 := by
  apply Nat.lt_of_mul_lt_mul_right (a:=k)
  have v : A+1≤81*k := by rcases e with ⟨l,a,b⟩|⟨l,a,b⟩ <;> omega
  rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left p (Nat.pow_pos (by decide)))
    (Nat.le_trans (altura n A) (Nat.mul_le_mul_left _ v))

theorem cotas {W D : Nat} (g : W+D≤28) (e : 2^(W+D)<3^W*81) :
    D≤14 ∧ (12≤D → 10≤W) ∧ (14≤D → 14≤W) := by
  have a : ∀ w ∈ List.range 14, 3^w*81≤2^(w+14) := by decide +kernel
  have b : ∀ w ∈ List.range 10, 3^w*81≤2^(w+12) := by decide +kernel
  have r : 14≤D → 14≤W := by
    intro u
    apply Nat.le_of_not_lt
    intro x
    have t := Nat.le_trans (a W (List.mem_range.mpr x))
      (Nat.pow_le_pow_right (by decide) (show W+14≤W+D by omega))
    omega
  refine ⟨by omega,?_,r⟩
  intro u
  apply Nat.le_of_not_lt
  intro x
  have t := Nat.le_trans (b W (List.mem_range.mpr x))
    (Nat.pow_le_pow_right (by decide) (show W+12≤W+D by omega))
  omega

#print axioms altura
#print axioms completa
#print axioms tope
#print axioms cotas
end PesoDesvio
