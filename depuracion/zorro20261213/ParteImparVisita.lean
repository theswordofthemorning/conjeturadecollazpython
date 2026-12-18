/- Precisión relativa al exponente de dos de a+1. -/
namespace ParteImparVisita

def Bin (a A : Nat) : Prop :=
  ∃ r u v : Nat, u%2=1 ∧ a+1=2^r*u ∧ A+1=2^r*(u+8*v)

variable {a A b B p q k : Nat}

theorem datos (h : Bin a A) : a ≤ A ∧ A%8=a%8 := by
  obtain ⟨r,u,v,_,e,f⟩ := h
  rw [Nat.mul_add,Nat.mul_left_comm (2^r) 8] at f
  omega

theorem par (h : Bin a A) : Bin (2*a) (2*A) := by
  have := datos h
  exact ⟨0,2*a+1,(A-a)/4,by omega,by simp,by simp; omega⟩

theorem vertical (h : Bin a A) : Bin (2*a+1) (2*A+1) := by
  obtain ⟨r,u,v,o,e,f⟩ := h
  refine ⟨r+1,u,v,o,?_,?_⟩ <;> rw [Nat.pow_succ',Nat.mul_assoc] <;> omega

theorem regreso (h : Bin a A) (r : a%2=1) :
    Bin ((3*a+1)/2) ((3*A+1)/2) := by
  obtain ⟨j,u,v,o,e,f⟩ := h
  cases j with
  | zero => omega
  | succ j =>
    rw [Nat.pow_succ',Nat.mul_assoc] at e f
    refine ⟨j,3*u,3*v,by omega,?_,?_⟩
    · rw [Nat.mul_left_comm]; omega
    rw [show 3*u+8*(3*v)=3*(u+8*v) by omega,Nat.mul_left_comm]
    omega

theorem doble (h : Bin a A) (e : 4*a=3*b+1) (f : 4*A=3*B+1) :
    Bin b B := by
  have := datos h
  refine ⟨1,(b+1)/2,(B-b)/16,by omega,by omega,by omega⟩

theorem impar (h : Bin a A) (e : 2*a=3*b+1) (f : 2*A=3*B+1) :
    Bin b B := by
  obtain ⟨r,u,v,o,y,z⟩ := h
  have cp : Nat.Coprime 3 (2^(r+1)) := Nat.Coprime.pow_right _ (by decide)
  have c : 3*(b+1)=2^(r+1)*u := by rw [Nat.pow_succ',Nat.mul_assoc]; omega
  have d : 3*(B+1)=2^(r+1)*(u+8*v) := by rw [Nat.pow_succ',Nat.mul_assoc]; omega
  have i := cp.dvd_of_dvd_mul_left (n:=u) (by rw [← c]; exact Nat.dvd_mul_right _ _)
  have j := cp.dvd_of_dvd_mul_left (n:=u+8*v) (by rw [← d]; exact Nat.dvd_mul_right _ _)
  have l : u = 3*(u/3) := by omega
  have m : u+8*v = 3*(u/3+8*(v/3)) := by omega
  refine ⟨r+1,u/3,v/3,by omega,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (n:=3) (by decide)
    rw [c,Nat.mul_left_comm 3,← l]
  apply Nat.eq_of_mul_eq_mul_left (n:=3) (by decide)
  rw [d,Nat.mul_left_comm 3,← m]

structure Control (p q k a A : Nat) : Prop where
  bin : Bin a A
  tres : 3^k ∣ A-a
  escala : p*(a+1) ≤ q*(A-a)

theorem resto (h : Control p q (k+1) a A) : A%3 = a%3 := by
  have := (datos h.bin).1
  have : 3 ∣ A-a := Nat.dvd_trans (by rw [Nat.pow_succ']; exact Nat.dvd_mul_right _ _) h.tres
  omega

theorem transportar (h : Control p q (k+1) a A) (r : Bin b B)
    (m n : Nat) (tipo : n=1 ∨ n=2 ∨ n=3)
    (d : n*(B-b)=m*(A-a)) (e : n*(b+1)≤m*(a+1)) :
    Control p q k b B := by
  refine ⟨r,?_,?_⟩
  · have u : 3^(k+1) ∣ n*(B-b) := d.symm ▸ Nat.dvd_mul_left_of_dvd h.tres m
    rcases tipo with rfl|rfl|rfl
    · rw [Nat.one_mul] at u
      exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) u
    · have c : Nat.Coprime (3^(k+1)) 2 := Nat.Coprime.pow_left _ (by decide)
      exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) (c.dvd_of_dvd_mul_left u)
    rw [Nat.pow_succ'] at u
    exact Nat.dvd_of_mul_dvd_mul_left (by decide) u
  apply Nat.le_of_mul_le_mul_left (c:=n) _ (by omega)
  rw [Nat.mul_left_comm n p,Nat.mul_left_comm n q,d]
  apply Nat.le_trans (Nat.mul_le_mul_left p e)
  rw [Nat.mul_left_comm p m,Nat.mul_left_comm q m]
  exact Nat.mul_le_mul_left m h.escala

#print axioms impar
#print axioms transportar
end ParteImparVisita
