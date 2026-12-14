/- Gatas, Leonas y Perdices. Pendientes de cada prefijo, en unidades de 1/32. -/
import Reinicios

namespace Vigentes
open Salidas Reinicios

def mide : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_,_,_ => true
  | k+1,x,a,b,l,u =>
    let c := 3^(x%2)*a
    let d := 2*b
    (l*d ≤ 32*c) && (32*c ≤ u*d) && mide k (T x) c d l u

theorem mide_alzar (k x a b l u t : Nat) :
    mide k (x+2^k*t) a b l u = mide k x a b l u := by
  induction k generalizing x a b t with
  | zero => rfl
  | succ k ih =>
    simp only [mide,(bit x k t).1,(bit x k t).2,ih]

theorem lee {k x a b l u : Nat} (h : mide k x a b l u = true) :
    ∀ i, 0<i → i≤k →
      l*(2^i*b) ≤ 32*(3^peso i x*a) ∧ 32*(3^peso i x*a) ≤ u*(2^i*b) := by
  induction k generalizing x a b with
  | zero => intro i hi hk; omega
  | succ k ih =>
    simp only [mide,Bool.and_eq_true,decide_eq_true_eq] at h
    intro j hj hk
    cases j with
    | zero => omega
    | succ i =>
      rw [peso,Nat.pow_add 3 (x%2),Nat.mul_comm (3^(x%2)),Nat.mul_assoc (3^peso i (T x)),
          Nat.pow_succ,Nat.mul_assoc (2^i)]
      cases i with
      | zero => simpa [peso] using h.1
      | succ i => exact ih h.2 _ (by omega) (by omega)

theorem pendiente (i x : Nat) : 3^peso i x*x ≤ 2^i*iterar i x := by
  induction i generalizing x with
  | zero => simp [peso, iterar]
  | succ i ih =>
    have h : 3^(x%2)*x ≤ 2*T x := by
      unfold T
      rcases Nat.mod_two_eq_zero_or_one x with e|e <;> simp [e] <;> omega
    rw [peso,iterar,Nat.pow_add,Nat.mul_comm (3^(x%2)),Nat.mul_assoc,Nat.pow_succ',
        Nat.mul_assoc]
    have f := Nat.mul_le_mul_left (3^peso i (T x)) h
    rw [Nat.mul_left_comm _ 2] at f
    exact Nat.le_trans f (Nat.mul_le_mul_left 2 (ih _))

def Banda (k x l u : Nat) : Prop :=
  ∀ i, 0<i → i≤k →
      l*2^i ≤ 32*3^peso i x ∧ 32*3^peso i x ≤ u*2^i

theorem altura {k x l u : Nat} (h : Banda k x l u) (i : Nat) (hi : 0<i) (hk : i≤k) :
    l*x ≤ 32*iterar i x := by
  have a := Nat.mul_le_mul_right x (h i hi hk).1
  rw [Nat.mul_comm l,Nat.mul_assoc,Nat.mul_assoc] at a
  have b := Nat.mul_le_mul_left 32 (pendiente i x)
  rw [Nat.mul_left_comm 32 (2^i)] at b
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans a b) (Nat.pow_pos (by decide))

def Pieza (k x s a b l m u : Nat) : Prop :=
  Control k x s a b ∧ Banda k x l u ∧ Banda k (x+1) m u

theorem extiende {k x s a b l m u : Nat} (hc : Control k x s a b)
    (h : mide k x 1 1 l u = true ∧ mide k (x+1) 1 1 m u = true) (t : Nat) :
    Pieza k (x+2^k*t) s (a+3^s*t) (b+3^s*t) l m u := by
  refine ⟨clase hc t,?_,?_⟩
  · have p := lee ((mide_alzar k x 1 1 l u t).trans h.1)
    simpa [Banda] using p
  · rw [show x+2^k*t+1=x+1+2^k*t by omega]
    have p := lee ((mide_alzar k (x+1) 1 1 m u t).trans h.2)
    simpa [Banda] using p

theorem corto (t : Nat) :
    Pieza 2 (1+2^2*t) 1 (1+3^1*t) (2+3^1*t) 16 16 64 := by
  apply extiende <;> first | (unfold Control; decide +kernel) | decide +kernel

theorem primera (t : Nat) :
    Pieza 51 (1513982993104891+2^51*t) 35
      (33638384699339849+3^35*t) (33638384699339848+3^35*t) 8 8 (32*6000) := by
  apply extiende <;> first | (unfold Control; decide +kernel) | decide +kernel

theorem segunda (t : Nat) :
    Pieza 52 (3809329748639739+2^52*t) 35
      (42318738095132996+3^35*t) (42318738095132995+3^35*t) 36 8 (32*3200) := by
  apply extiende <;> first | (unfold Control; decide +kernel) | decide +kernel

theorem entrada (t : Nat) :
    Pieza 53 (5082385058103291+2^53*t) 37
      (254076337214392346+3^37*t) (254076337214392345+3^37*t) 36 8 (32*13500) := by
  apply extiende <;> first | (unfold Control; decide +kernel) | decide +kernel

theorem final (t : Nat) :
    Pieza 58 (264810192172307783+2^58*t) 39
      (3723264435858656327+3^39*t) (3723264435858656327+3^39*t) 3 3 (32*7600) := by
  apply extiende <;> first | (unfold Control; decide +kernel) | decide +kernel

theorem fusion_larga (t : Nat) :
    Pieza 63 (3181708348915449851+2^63*t) 45
      (1019124173478007183607+3^45*t) (1019124173478007183607+3^45*t) 36 8 (32*260000) := by
  apply extiende <;> first | (unfold Control; decide +kernel) | decide +kernel

#print axioms lee
#print axioms altura
#print axioms corto
#print axioms primera
#print axioms segunda
#print axioms entrada
#print axioms final
#print axioms fusion_larga
end Vigentes
