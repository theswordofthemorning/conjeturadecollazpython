/- Parametrización exacta de cada una de las doce clases candidatas. -/
import ArcoY
namespace TablaArcoY
open ArcoY FibraRegreso

def dato : Nat → Nat → Nat × Nat
  | 0,0 => (24,10)
  | 0,1 => (72,15)
  | 1,0 => (8,5)
  | 1,1 => (168,53)
  | 2,0 => (40,38)
  | 2,1 => (232,110)
  | 3,0 => (488,695)
  | 3,1 => (104,74)
  | 4,0 => (616,1316)
  | 4,1 => (1384,1478)
  | 5,0 => (360,1154)
  | 5,1 => (872,1397)
  | _,_ => (0,0)

variable {e c n m a b : Nat}

theorem base (u : e≤5) (w : c≤1) :
    (dato e c).1 < 2^(e+6+c) ∧ Arco e c (dato e c).1 (dato e c).2 := by
  let v := (4*(dato e c).2+1)/3^e
  suffices (dato e c).1<2^(e+6+c) ∧ Valor (dato e c).2 e v ∧
      27*(dato e c).1+8=2^(e+4+c)*v from
    ⟨this.1,u,w,v,this.2⟩
  have p : e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 := by omega
  have q : c=0 ∨ c=1 := by omega
  unfold v Valor
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases q with rfl|rfl <;> decide

theorem diferencia (p : Arco e c n m) (q : Arco e c a b) :
    2^(e+6+c) ∣ n-a := by
  have k : (2^(e+6+c)*m+2^(e+4+c))-(2^(e+6+c)*b+2^(e+4+c)) =
      (3^(e+3)*n+8*3^e)-(3^(e+3)*a+8*3^e) := by rw [ecuacion p,ecuacion q]
  rw [Nat.add_sub_add_right,Nat.add_sub_add_right,← Nat.mul_sub] at k
  apply ((show Nat.Coprime 2 3 by decide).pow_left (e+6+c) |>.pow_right (e+3)).dvd_of_dvd_mul_left
  rw [Nat.mul_sub,← k]
  exact Nat.dvd_mul_right _ _

theorem levantar (p : Arco e c a b) (q : Nat) :
    Arco e c (a+2^(e+6+c)*q) (b+3^(e+3)*q) := by
  obtain ⟨u,w,v,⟨h,g⟩,k⟩ := p
  refine ⟨u,w,v+108*q,⟨?_,by omega⟩,?_⟩
  · rw [Nat.pow_add 3,Nat.mul_comm (3^e),Nat.mul_assoc,Nat.mul_add (3^e),
        Nat.mul_left_comm (3^e)]
    omega
  rw [show e+6+c=2+(e+4+c) by omega,Nat.pow_add,Nat.mul_assoc,
      Nat.mul_add (2^(e+4+c)),Nat.mul_left_comm (2^(e+4+c))]
  omega

theorem tabla (u : e≤5) (w : c≤1) :
    Arco e c n m ↔ ∃ q, n=(dato e c).1+2^(e+6+c)*q ∧ m=(dato e c).2+3^(e+3)*q := by
  obtain ⟨x,y⟩ := base u w
  constructor
  · intro p
    have f := Nat.eq_zero_of_dvd_of_lt (diferencia y p) (by omega)
    obtain ⟨q,k⟩ := diferencia p y
    have g : n=(dato e c).1+2^(e+6+c)*q := by omega
    refine ⟨q,g,?_⟩
    have t := ecuacion p
    rw [g,← ecuacion (levantar y q)] at t
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_right_cancel t)
  rintro ⟨q,rfl,rfl⟩
  exact levantar y q

end TablaArcoY
#print axioms TablaArcoY.base
#print axioms TablaArcoY.tabla
