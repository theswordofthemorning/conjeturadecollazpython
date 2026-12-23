import CodexBTachaPadres
import CodexBResiduoTrazo

/- Codex B · Puntos de partida permitidos para una lista ordenada
   de visitas antes de cualquier descenso. -/
namespace CodexBArranque
open Salidas Reinicios QuinceMenos
attribute [local irreducible] T iterar peso pendientes
variable {d r i j x a b : ℕ}

def Padre (r : ℕ) := r∈pendientes
def P (r t : ℕ) := r+589824*t

def bueno : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,a,b => decide (2*b<a)
  | d+1,x,a,b =>
    let m := a*3^(x%2)
    decide (2*b<m) && bueno d (T x) m (2*b)

def marca (r : ℕ) :=
  decide (r%2=1 ∧ (r%9=0 ∨ r%9=1 ∨ r%9=3 ∨ r%9=6 ∨ r%9=7)) &&
    bueno 16 r 1 1

theorem valida (h : bueno d x a b=true) :
    (∀ i, 0 < i → i≤d → b*2^i<a*3^peso i x) ∧ 2*b*2^d<a*3^peso d x := by
  induction d generalizing x a b with
  | zero =>
    simp only [bueno,decide_eq_true_eq] at h
    exact ⟨by omega,by simpa only [peso,pow_zero,mul_one]⟩
  | succ d ih =>
    rw [bueno,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨f,g⟩ := ih h.2
    constructor
    · rintro (_|i) l u
      · omega
      rw [peso,pow_succ' 2,pow_add 3,←mul_assoc,←mul_assoc,mul_comm b 2]
      cases i with
      | zero => simpa only [peso,pow_zero,mul_one] using h.1
      | succ i => exact f (i+1) (by omega) (by omega)
    rw [peso,pow_succ' 2 d,pow_add 3,←mul_assoc,←mul_assoc,mul_right_comm 2 b 2,mul_assoc 2 2 b]
    exact g

theorem rasgo (h : marca r=true) :
    r%2=1 ∧ (r%9=0 ∨ r%9=1 ∨ r%9=3 ∨ r%9=6 ∨ r%9=7) ∧
    (∀ i, 0 < i → i≤16 → 2^i<3^peso i r) ∧ 2*2^16<3^peso 16 r := by
  rw [marca,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,by simpa using valida h.2⟩

theorem traslada (t : ℕ) (l : i≤16) : peso i (P r t)=peso i r := by
  have f : P r t=r+2^i*(2^(16-i)*(9*t)) := by
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le l,P]
    ring
  rw [f,(alzar _ _ _).2]

theorem mayor (h : marca r=true) (p : 0<r) (t : ℕ) :
    (∀ i, 0 < i → i≤16 → P r t < iterar i (P r t)) ∧
    2*P r t < iterar 16 (P r t) := by
  obtain ⟨_,_,a,b⟩ := rasgo h
  have q : 0<P r t := by unfold P;omega
  constructor
  · intro i e l
    have u := BasesPadres.cota i (P r t)
    rw [traslada t l] at u
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (a i e l) q) u)
  have u := BasesPadres.cota 16 (P r t)
  rw [traslada t le_rfl] at u
  have v := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b q) u
  rw [mul_comm 2, mul_assoc] at v
  exact Nat.lt_of_mul_lt_mul_left v

end CodexBArranque
#print axioms CodexBArranque.rasgo
#print axioms CodexBArranque.mayor
