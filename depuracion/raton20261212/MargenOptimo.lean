/- Cota de redondeo y descarte finito de los plazos cortos. -/
import MargenPeriodo
namespace SeparacionP
open Salidas TresUnos SieteRelojes PositivasP

theorem sexto (k n : Nat) :
    6*(2^k*iterar k n)≤6*(3^(peso k n)*n)+2^k*3^(peso k n) := by
  induction k generalizing n with
  | zero => simp [iterar,peso]
  | succ k ih =>
    have hh := ih (T n)
    let r := 3^(peso k (T n))
    change 6*(2^k*iterar k (T n))≤6*(r*T n)+2^k*r at hh
    rw [iterar,peso,Nat.pow_succ',Nat.mul_assoc,Nat.pow_add]
    change 6*(2*(2^k*iterar k (T n)))≤6*(r*3^(n%2)*n)+(2*2^k)*(r*3^(n%2))
    by_cases he : n%2=0
    · have hv : 2*(r*T n)=r*n := by
        rw [Nat.mul_left_comm,show 2*T n=n by unfold T;rw [if_pos he]; omega]
      rw [he,Nat.pow_zero,Nat.mul_one,Nat.mul_assoc 2 (2^k)]
      omega
    cases k with
    | zero =>
      unfold r
      simp [iterar,peso,show n%2=1 by omega,T] <;> omega
    | succ k =>
      have hv : 2*(r*T n)=3*(r*n)+r := by
        rw [Nat.mul_left_comm,show 2*T n=3*n+1 by unfold T;rw [if_neg he]; omega,
          Nat.mul_add,Nat.mul_one,Nat.mul_left_comm r]
      have hm := Nat.mul_le_mul_right r (show 2≤2^(k+1) from
        Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤k+1))
      rw [show n%2=1 by omega,Nat.pow_one,Nat.mul_comm r 3,Nat.mul_assoc 3 r n,
        Nat.mul_assoc 2 (2^_),Nat.mul_left_comm (2^_) 3]
      omega

theorem un_lado {k A B p q : Nat} (he : iterar k A=iterar k B)
    (hp : peso k A+p=peso k B+q) :
    6*(3^q*A)≤6*(3^p*B)+2^k*3^p := by
  have hl := (Dirigir.producto k A).1
  rw [he] at hl
  have h := Nat.mul_le_mul_left (3^p) (Nat.le_trans (Nat.mul_le_mul_left 6 hl) (sexto k B))
  rw [Nat.mul_left_comm (3^p) 6,←Nat.mul_assoc (3^p),←Nat.pow_add,
      show p+peso k A=peso k B+q by omega,Nat.pow_add,Nat.mul_add] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=peso k B) (by decide : 0<3))
  rw [Nat.mul_add (3^(peso k B))]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

def Admite (k a b p q : Nat) : Prop :=
  p≤q+k ∧ q≤p+k ∧ 6*(3^q*a)≤6*(3^p*b)+2^k*3^p ∧ 6*(3^p*b)≤6*(3^q*a)+2^k*3^q

instance (k a b p q : Nat) : Decidable (Admite k a b p q) := by unfold Admite; infer_instance

theorem podar {k a b p q v : Nat} (h : Alineado k a b p q v) : Admite k a b p q := by
  obtain ⟨he,hp⟩ := h
  have hu := Dirigir.peso_le k (a+3^p*v)
  have hw := Dirigir.peso_le k (b+3^q*v)
  have h1 := un_lado he hp
  have h2 := un_lado he.symm hp.symm
  rw [Nat.mul_add (3^q),Nat.mul_add (3^p),Nat.mul_left_comm (3^q) (3^p),
      Nat.mul_add 6,Nat.mul_add 6] at h1 h2
  unfold Admite
  omega

#print axioms sexto
#print axioms podar


theorem bit (a p z v : Nat) :
    T (a+3^p*(z+2*v))=T (a+3^p*z)+3^(p+(a+3^p*z)%2)*v ∧
    (a+3^p*(z+2*v))%2=(a+3^p*z)%2 := by
  rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_left_comm (3^p) 2,Nat.pow_add,
    Nat.mul_comm (3^p) (3^_),Nat.mul_assoc]
  have ht := trasladar 1 (a+3^p*z) (3^p*v)
  simp only [iterar,peso,Nat.zero_add,Nat.pow_one] at ht
  exact ⟨ht,by omega⟩

theorem quitar (k a b p q z v : Nat) :
    Alineado (k+1) a b p q (z+2*v) ↔
    Alineado k (T (a+3^p*z)) (T (b+3^q*z)) (p+(a+3^p*z)%2) (q+(b+3^q*z)%2) v := by
  simp only [Alineado,iterar,peso,(bit a p z v).1,(bit b q z v).1,(bit a p z v).2,(bit b q z v).2]
  exact and_congr_right fun _ => by omega

def posible : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,a,b,p,q => a==b && p==q
  | k+1,a,b,p,q =>
    if Admite (k+1) a b p q then
      posible k (T a) (T b) (p+a%2) (q+b%2) ||
      posible k (T (a+3^p)) (T (b+3^q)) (p+(a+3^p)%2) (q+(b+3^q)%2)
    else false

theorem exactitud (k a b p q : Nat) :
    posible k a b p q=true ↔ ∃ v, Alineado k a b p q v := by
  induction k generalizing a b p q with
  | zero =>
    simp only [posible,Bool.and_eq_true,beq_iff_eq,Alineado,iterar,peso,Nat.zero_add]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨0,rfl,rfl⟩
    rintro ⟨v,h,rfl⟩
    exact ⟨Nat.add_right_cancel h,rfl⟩
  | succ k ih =>
    rw [posible]
    split
    · rw [Bool.or_eq_true,ih,ih]
      have h0 := quitar k a b p q 0
      have h1 := quitar k a b p q 1
      simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at h0 h1
      constructor
      · rintro (⟨v,h⟩|⟨v,h⟩)
        · exact ⟨_,(h0 v).mpr h⟩
        exact ⟨_,(h1 v).mpr h⟩
      rintro ⟨v,h⟩
      rcases (show v=0+2*(v/2) ∨ v=1+2*(v/2) by omega) with he|he <;> rw [he] at h
      · exact Or.inl ⟨_,(h0 _).mp h⟩
      exact Or.inr ⟨_,(h1 _).mp h⟩
    next hn => exact ⟨fun he => Bool.noConfusion he,fun ⟨_,h⟩ => False.elim (hn (podar h))⟩

#print axioms exactitud


def tabla (x m k : Nat) := ∃ j : Fin 7,
  let d := j.val+1
  posible k (iterar m x) (iterar m (destino x d)) (peso m x) (peso m (destino x d)+2*d)=true

instance (x m k : Nat) : Decidable (tabla x m k) := by unfold tabla; infer_instance

theorem calcular (x m k : Nat) : tabla x m k ↔ Opcion x m k := by
  constructor
  · rintro ⟨j,h⟩
    dsimp only at h
    obtain ⟨v,hv⟩ := (exactitud _ _ _ _ _).mp h
    exact ⟨v,j.val+1,by omega,by omega,hv⟩
  rintro ⟨v,d,hd,hu,h⟩
  refine ⟨⟨d-1,by omega⟩,?_⟩
  dsimp only
  rw [Nat.sub_add_cancel hd]
  exact (exactitud _ _ _ _ _).mpr ⟨v,h⟩

def Borde (x m k : Nat) := ¬tabla x m k ∧ tabla x m (k+1)
instance (x m k : Nat) : Decidable (Borde x m k) := by unfold Borde; infer_instance

def Primero (x m C k : Nat) :=
    (∀ t, 0<t → ¬Encuentro (x+2^m*(C*t)) (m+k)) ∧
    ∃ t, 0<t ∧ Encuentro (x+2^m*(C*t)) (m+(k+1))

theorem minimo {x n k C D : Nat} (hx : 0<x) (hc : C%2=1)
    (he : EnCiclo x n) (hb : Borde x n k) (r : Nat)
    (hs : Separados (n+2*r+k+14) D) (hl : D*(2^(n+2*r+k)*destino x 7)<3^(n+2*r)*C) :
    Primero x (n+2*r) C k := by
  refine ⟨fun t ht h => hb.1 ?_,opcion_encuentro hc ?_⟩
  · exact (calcular _ _ _).mpr ((repetir he k r).mp
      ((exacto hx hc hs hl).mp ⟨t,ht,h⟩))
  exact (repetir he _ r).mpr ((calcular _ _ _).mp hb.2)

#print axioms calcular
#print axioms minimo
end SeparacionP
