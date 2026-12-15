/- Certificado de comparación de 3^p con 2^q. En cada cuadrado se
   conservan intervalos enteros dirigidos. No se calculan logaritmos. -/
namespace Franjas.Escala
set_option maxHeartbeats 4000000

structure Cota where
  e : Nat
  l : Nat
  u : Nat

def Vale (M p : Nat) (r : Cota) :=
  r.l*2^r.e≤M*3^p ∧ M*3^p≤r.u*2^r.e

def reajuste (M t : Nat) :=
  if 8*M*M≤t then 3 else if 4*M*M≤t then 2 else if 2*M*M≤t then 1 else 0

def cuadrar (M a : Nat) (r : Cota) : Cota :=
  let l := r.l*r.l*3^a
  let u := r.u*r.u*3^a
  let d := reajuste M l
  let b := M*2^d
  ⟨r.e+r.e+d,l/b,u/b+1⟩

theorem correcto {M p : Nat} {r : Cota} (h : 0<M) (v : Vale M p r) (a : Nat) :
    Vale M (p+p+a) (cuadrar M a r) := by
  let d := reajuste M (r.l*r.l*3^a)
  let b := M*2^d
  have hb : 0<b := Nat.mul_pos h (Nat.two_pow_pos d)
  have l : r.l*r.l*3^a/b*b≤r.l*r.l*3^a := Nat.div_mul_le_self _ _
  have u : r.u*r.u*3^a≤(r.u*r.u*3^a/b+1)*b := by
    rw [Nat.mul_comm _ b]
    exact Nat.le_of_lt (Nat.lt_mul_div_succ _ hb)
  unfold Vale
  change (r.l*r.l*3^a/b)*2^(r.e+r.e+d)≤M*3^(p+p+a) ∧
    M*3^(p+p+a)≤(r.u*r.u*3^a/b+1)*2^(r.e+r.e+d)
  rw [Nat.pow_add 2,Nat.pow_add 2,Nat.pow_add 3 (p+p),Nat.pow_add 3 p p]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ h
    calc
      _ = (r.l*r.l*3^a/b*b)*(2^r.e*2^r.e) := by unfold b; ac_rfl
      _ ≤ (r.l*r.l*3^a)*(2^r.e*2^r.e) := Nat.mul_le_mul_right _ l
      _ = (r.l*2^r.e)*(r.l*2^r.e)*3^a := by ac_rfl
      _ ≤ (M*3^p)*(M*3^p)*3^a := Nat.mul_le_mul_right _ (Nat.mul_le_mul v.1 v.1)
      _ = _ := by ac_rfl
  · apply Nat.le_of_mul_le_mul_left _ h
    calc
      _ = (M*3^p)*(M*3^p)*3^a := by ac_rfl
      _ ≤ (r.u*2^r.e)*(r.u*2^r.e)*3^a := Nat.mul_le_mul_right _ (Nat.mul_le_mul v.2 v.2)
      _ = (r.u*r.u*3^a)*(2^r.e*2^r.e) := by ac_rfl
      _ ≤ ((r.u*r.u*3^a/b+1)*b)*(2^r.e*2^r.e) := Nat.mul_le_mul_right _ u
      _ = _ := by unfold b; ac_rfl

def construir (M : Nat) : Nat → Nat → Cota
  | 0,_ => ⟨0,M,M⟩
  | k+1,p => cuadrar M (p%2) (construir M k (p/2))

theorem lectura {M p k : Nat} (h : 0<M) (a : p<2^k) : Vale M p (construir M k p) := by
  induction k generalizing p with
  | zero =>
    rw [show p=0 by omega]
    simp [construir,Vale]
  | succ k ih =>
    rw [Nat.pow_succ] at a
    have v := correcto h (ih (p:=p/2) (by omega)) (p%2)
    rw [show p/2+p/2+p%2=p by omega] at v
    exact v

def revisa (p q G : Nat) (alto : Bool) : Bool :=
  let M := 2^96
  let r := construir M 30 p
  p<2^30 && r.e≤q &&
    if alto then decide ((G+1)*M*2^(q-r.e)≤G*r.l)
    else decide ((G+1)*r.u≤G*M*2^(q-r.e))

theorem comparar {p q G : Nat} {alto : Bool} (s : revisa p q G alto) :
    if alto then (G+1)*2^q≤G*3^p else (G+1)*3^p≤G*2^q := by
  let M := 2^96
  let r := construir M 30 p
  have h : 0<M := Nat.two_pow_pos _
  simp only [revisa,Bool.and_eq_true,decide_eq_true_eq] at s
  have c := lectura h s.1.1
  have e : 2^q = 2^(q-r.e)*2^r.e := by
    rw [←Nat.pow_add,Nat.sub_add_cancel s.1.2]
  rw [e]
  split
  · next z =>
    have g := s.2
    rw [if_pos z,decide_eq_true_eq] at g
    apply Nat.le_of_mul_le_mul_left _ h
    calc
      _ = (G+1)*M*2^(q-r.e)*2^r.e := by ac_rfl
      _ ≤ G*r.l*2^r.e := Nat.mul_le_mul_right _ g
      _ ≤ G*(M*3^p) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ c.1
      _ = _ := by ac_rfl
  · next z =>
    have g := s.2
    rw [if_neg z,decide_eq_true_eq] at g
    apply Nat.le_of_mul_le_mul_left _ h
    calc
      _ = (G+1)*(M*3^p) := by ac_rfl
      _ ≤ (G+1)*(r.u*2^r.e) := Nat.mul_le_mul_left _ c.2
      _ = (G+1)*r.u*2^r.e := by ac_rfl
      _ ≤ G*M*2^(q-r.e)*2^r.e := Nat.mul_le_mul_right _ g
      _ = _ := by ac_rfl

#print axioms comparar
end Franjas.Escala
