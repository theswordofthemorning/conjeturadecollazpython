import CodexBVariacion
import Mathlib.Tactic.Ring

/- Codex B. Los centros en una banda de cocientes. -/
namespace CodexBEscalas
open Salidas Reinicios CodexBVariacion

def coste (j x : ℕ) : ℚ := ((iterar j x:ℚ)+1)*inversa j x

theorem creceCoste (n x : ℕ) : coste n x ≤ coste (n+1) x := by
  have s : 3^(iterar n x%2)*(iterar n x+1) ≤ 2*(T (iterar n x)+1) := by
    generalize iterar n x=v
    unfold T
    rcases Nat.mod_two_eq_zero_or_one v with h|h <;> rw [h] <;> simp <;> omega
  have e : (3:ℚ)^(iterar n x%2)*((iterar n x:ℚ)+1) ≤ 2*((T (iterar n x):ℚ)+1) := by
    exact_mod_cast s
  unfold coste inversa
  rw [salto,sumar,show iterar 1 (iterar n x)=T (iterar n x) by rfl,pow_succ,pow_add]
  field_simp
  linarith

theorem inicio (n x : ℕ) : (x:ℚ)+1≤coste n x := by
  induction n with
  | zero => simp [coste,inversa,iterar,peso]
  | succ n ih => exact le_trans ih (creceCoste n x)

theorem impares {m n : ℕ} {C : ℚ} (h : coste n (2*m+1)<2*C) :
    (m:ℚ)+1<C := by
  have g:=lt_of_le_of_lt (inicio _ _) h
  push_cast at g
  linarith

theorem avanza {a b c d j : ℕ} {s : ℚ}
    (h : a<b)
    (lo : s≤(2:ℚ)^a / (2^j*3^c))
    (hi : (2:ℚ)^b / (2^j*3^d)<2*s) : c<d := by
  by_contra! e
  have p : (2:ℚ)^(a+1)≤2^b := pow_le_pow_right₀ (by norm_num) h
  have q : (3:ℚ)^d≤3^c := pow_le_pow_right₀ (by norm_num) e
  have w : (2:ℚ)^(a+1) / (2^j*3^c) ≤ (2:ℚ)^b / (2^j*3^d) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (mul_le_mul p (mul_le_mul_of_nonneg_left q (by positivity)) (by positivity) (by positivity))
  rw [pow_succ,mul_comm ((2:ℚ)^a),mul_div_assoc] at w
  exact (not_lt.mpr (le_trans (mul_le_mul_of_nonneg_left lo (by norm_num)) w)) hi

theorem bajo {C Z R : ℚ} {h k : ℕ}
    (z : 0<Z) (r : 0<R) (q : C≤R*3^h*Z) (e : h≤k) :
    C/(3^k*Z)≤R := by
  apply (div_le_iff₀ (by positivity)).mpr
  rw [←mul_assoc]
  exact le_trans q (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) e) r.le) z.le)

def caras (y : ℕ) (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => caras y p n + if p n then 1 else 0

theorem contar {y : ℕ} {p : ℕ → Bool} {m : ℚ} (n : ℕ)
    (h : ∀ i < n, p i → m≤inversa i y) :
    (caras y p n:ℚ)*m≤total y n := by
  induction n with
  | zero => simp [caras,total]
  | succ n ih =>
    have a:=ih (fun i v=>h i (Nat.lt_succ_of_lt v))
    rw [caras,total]
    by_cases t : p n
    · rw [ite_eq_left t,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add a (h _ (Nat.lt_succ_self n) t)
    rw [ite_eq_right t,Nat.add_zero]
    exact le_trans a (le_add_of_nonneg_right (by unfold inversa; positivity))

theorem carasAcotadas {y n k : ℕ} {Z C : ℚ} {p : ℕ → Bool}
    (z : 0<Z) (c : 0<C) (d : coste n y<2*C)
    (h : ∀ i ≤ n, p i → ∃ a ≤ k, C≤inversa i y*3^a*Z) :
    (caras y p (n+1):ℚ)<8*3^k*Z := by
  have t : ∀ i < n+1, p i → C/(3^k*Z)≤inversa i y := by
    intro i g f
    obtain ⟨a,v,w⟩:=h i (Nat.le_of_lt_succ g) f
    exact bajo z (by unfold inversa; positivity) w v
  have u:=lt_of_le_of_lt (contar _ t) (techo d)
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity)] at u
  apply lt_of_mul_lt_mul_right _ c.le
  linarith

#print axioms inicio
#print axioms impares
#print axioms avanza
#print axioms carasAcotadas
end CodexBEscalas
