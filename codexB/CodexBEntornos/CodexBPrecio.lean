import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Codex B. La progresión geométrica de relojes en una clase impar.
   a = A m, b = B-K, p = 1/(m 2^K), t = inverso del primer precio.
   El número de puntos en el intervalo se da como cota de entrada. -/
namespace CodexBPrecio

def saldo (a b p t : ℚ) := 2*p*a*t + (1-p*b)*(4/3)*t^2

theorem consume (a b p t : ℚ) :
    saldo a b p t = (p*(a-b*t)+t)*t + saldo a b p (t/2) := by
  unfold saldo
  ring

theorem positivo {a b p t : ℚ} (hp : 0≤p) (ht : 0≤t) (bpos : 0<b) (hb : b*t≤a) :
    0≤saldo a b p t := by
  unfold saldo
  have k:=mul_le_mul_of_nonneg_right hb (mul_nonneg hp ht)
  nlinarith [mul_nonneg hp (sq_nonneg t),sq_nonneg t,
    mul_nonneg (mul_nonneg hp ht) (show 0≤a from le_trans (mul_nonneg bpos.le ht) hb)]

theorem maximo {a b p t : ℚ} (hp : 0≤p) (ht : 0≤t) (hb : 0<b) (c : b*t≤a) :
    saldo a b p t ≤ 3*p*a^2/(4*b) + 4*a^2/(3*b^2) := by
  have u : 2*p*a*t-p*b*(4/3)*t^2 ≤ 3*p*a^2/(4*b) := by
    field_simp
    nlinarith [mul_nonneg hp (sq_nonneg (3*a-4*b*t))]
  have v : (4/3)*t^2 ≤ 4*a^2/(3*b^2) := by
    field_simp
    nlinarith [mul_self_le_mul_self (mul_nonneg hb.le ht) c]
  unfold saldo
  linarith

def coste (a b p t : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => (p*(a-b*t)+t)*t + coste a b p (t/2) n

theorem telescopica {a b p t : ℚ} (hp : 0≤p) (ht : 0≤t) (hb : 0<b)
    (c : b*t≤a) (n : ℕ) : coste a b p t n ≤ saldo a b p t := by
  induction n generalizing t with
  | zero => exact positivo hp ht hb c
  | succ n ih =>
    rw [coste,consume]
    exact add_le_add_right (ih (t:=t/2) (by linarith)
      (by nlinarith [mul_nonneg hb.le ht])) _

theorem porClase {A b m d t : ℚ} (hm : 0<m) (hd : 0<d) (ht : 0≤t)
    (hb : 0<b) (c : b*t≤A*m) (n : ℕ) :
    coste (A*m) b (1/(m*d)) t n ≤ 3*A^2*m/(4*b*d) + 4*A^2*m^2/(3*b^2) := by
  apply le_trans (telescopica (by positivity) ht hb c n)
  apply le_trans (maximo (by positivity) ht hb c)
  apply le_of_eq
  field_simp

#print axioms consume
#print axioms maximo
#print axioms porClase
end CodexBPrecio
