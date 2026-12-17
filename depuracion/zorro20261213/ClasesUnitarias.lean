/- Congruencias exactas por palabra de exponentes. El centro se escribe X=s+1.
   En ambas listas, la cabeza es el vecino más cercano al centro. -/
import AritmeticaUnitaria
namespace ClasesUnitarias
open AritmeticaUnitaria

def E (r X Y : Nat) := 3^r*X+2^r=2^(r+1)*Y

def Futuro (r : Nat) : List Nat → Nat → Prop
  | [],X => (3^r*X)%2^(r+2)=(3*2^r)%2^(r+2)
  | q::l,X => ∃ Y, E r X Y ∧ Futuro q l Y

def Pasado (a : Nat) : List Nat → Nat → Prop
  | [],Y => Y%3=a%3
  | r::l,Y => ∃ X, E r X Y ∧ Pasado a l X

def bits (r : Nat) : List Nat → Nat
  | [] => r+2
  | q::l => r+1+bits q l

def trits : List Nat → Nat
  | [] => 1
  | r::l => r+trits l

variable {X Y r k a : Nat}

theorem mayor (h : E r X Y) : 0<X ∧ 0<Y := by
  unfold E at h
  rw [Nat.pow_succ,Nat.mul_assoc] at h
  have := Nat.pow_pos (n:=r) (by decide : 0<2)
  constructor
  · by_cases u : X=0
    · rw [u,Nat.mul_zero,Nat.zero_add] at h
      have := Nat.eq_of_mul_eq_mul_left this (show 2^r*1=2^r*(2*Y) by simpa using h)
      omega
    omega
  by_cases u : Y=0
  · rw [u,Nat.mul_zero] at h; omega
  omega

theorem alFrente (r X a k : Nat) :
    (∃ Y, E r X Y ∧ Y%2^k=a%2^k) ↔
    (3^r*X+2^r)%2^(r+1+k)=(2^(r+1)*a)%2^(r+1+k) := by
  rw [Nat.pow_add]
  constructor
  · rintro ⟨Y,h,u⟩
    unfold E at h
    rw [h,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,u]
  intro h
  have u : 2^(r+1) ∣ 3^r*X+2^r := by
    apply Nat.dvd_of_mod_eq_zero
    have z := congrArg (· % 2^(r+1)) h
    simp only [Nat.mod_mul_right_mod,Nat.mul_mod_right] at z
    exact z
  obtain ⟨Y,v⟩ := u
  rw [v,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at h
  exact ⟨Y,v,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h⟩

theorem atras (r Y a k : Nat) (p : 0<Y) :
    (∃ X, E r X Y ∧ X%3^k=a%3^k) ↔
    (2^(r+1)*Y)%3^(r+k)=(3^r*a+2^r)%3^(r+k) := by
  rw [Nat.pow_add 3]
  have c : Nat.Coprime (3^r*3^k) 1 := by simp
  have b := Nat.le_mul_of_pos_right (2^(r+1)) p
  rw [Nat.pow_succ] at b
  have e : ∃ z, 2^(r+1)*Y=z+2^r :=
    ⟨2^(r+1)*Y-2^r,by rw [Nat.pow_succ]; omega⟩
  obtain ⟨z,h⟩ := e
  rw [h,show (z+2^r)%(3^r*3^k)=(3^r*a+2^r)%(3^r*3^k) ↔
       z%(3^r*3^k)=3^r*a%(3^r*3^k) by
        simpa only [Nat.one_mul] using (cancelar (x:=z) (y:=3^r*a) (b:=2^r) c)]
  constructor
  · rintro ⟨X,u,v⟩
    unfold E at u
    rw [show z=3^r*X by omega,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,v]
  intro g
  have u : 3^r ∣ z := by
    apply Nat.dvd_of_mod_eq_zero
    have v := congrArg (· % 3^r) g
    simp only [Nat.mod_mul_right_mod,Nat.mul_mod_right] at v
    exact v
  obtain ⟨X,rfl⟩ := u
  rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at g
  exact ⟨X,h.symm,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) g⟩

theorem una (r : Nat) (l : List Nat) :
    ∃ u, ∀ X, Futuro r l X ↔ X%2^(bits r l)=u%2^(bits r l) := by
  induction l generalizing r with
  | nil => exact binaria r 0 (3*2^r) (r+2)
  | cons q l ih =>
    obtain ⟨a,h⟩ := ih q
    obtain ⟨u,v⟩ := binaria r (2^r) (2^(r+1)*a) (r+1+bits q l)
    refine ⟨u,fun X => ?_⟩
    simp only [Futuro,bits,h,alFrente,v]

theorem rama (a : Nat) (l : List Nat) :
    ∃ u, ∀ Y, 0<Y → (Pasado a l Y ↔ Y%3^(trits l)=u%3^(trits l)) := by
  induction l with
  | nil => exact ⟨a,fun _ _ => Iff.rfl⟩
  | cons r l ih =>
    obtain ⟨b,h⟩ := ih
    obtain ⟨u,v⟩ := ternaria (r+1) (3^r*b+2^r) (r+trits l)
    refine ⟨u,fun Y p => ?_⟩
    rw [trits,← v,← atras r Y b _ p,Pasado]
    exact exists_congr fun X => and_congr_right fun e => h X (mayor e).1

theorem disjuntas (l : List Nat) (X : Nat) :
    Pasado 1 l X → Pasado 2 l X → False := by
  induction l generalizing X with
  | nil => simp only [Pasado]; omega
  | cons r l ih =>
    rintro ⟨Y,h,b⟩ ⟨Z,f,c⟩
    unfold E at h f
    have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3))
      (show 3^r*Y=3^r*Z by omega)
    subst Z
    exact ih _ b c

end ClasesUnitarias
#print axioms ClasesUnitarias.una
#print axioms ClasesUnitarias.rama
#print axioms ClasesUnitarias.disjuntas
