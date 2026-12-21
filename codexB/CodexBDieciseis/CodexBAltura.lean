import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Codex B. Al salir de la franja superior se permiten incluso todas
   las prolongaciones. El coste es uniforme en las columnas ternarias. -/
namespace CodexBAltura

def arriba (q j w : ℕ) : Prop := 4961*j/7863+q < w
instance (q j w : ℕ) : Decidable (arriba q j w) := by unfold arriba; infer_instance

def salidas (q j w : ℕ) : ℕ → ℕ
  | 0 => if arriba q j w then 1 else 0
  | n+1 => if arriba q j w then 2^(n+1)
           else salidas q (j+1) w n + salidas q (j+1) (w+1) n

set_option maxHeartbeats 3000000 in
theorem tabla : ∀ j : Fin 390, 2^j.val < 3^(4961*j.val/7863+1) := by
  decide +kernel

theorem cruce {q j w : ℕ} (hj : j≤389) (s : arriba q j w) :
    3^q*2^j < 3^w := by
  have t : 2^j < 3^(4961*j/7863+1) := tabla ⟨j, by omega⟩
  have a := Nat.mul_lt_mul_of_pos_left t (by exact Nat.pow_pos (by decide : 0<3) : 0<3^q)
  rw [←Nat.pow_add] at a
  refine Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) ?_)
  unfold arriba at s
  omega

theorem global (q j w n : ℕ) (hj : j+n≤389) :
    3^q*2^j*salidas q j w n ≤ 3^w*2^n := by
  induction n generalizing j w with
  | zero =>
    rw [salidas]
    split
    · simpa using (cruce (q:=q) (by omega : j≤389) (by assumption : arriba q j w)).le
    · simp
  | succ n ih =>
    rw [salidas]
    split
    · exact Nat.mul_le_mul_right _ (cruce (by omega) (by assumption)).le
    have a:=ih (j+1) w (by omega)
    have b:=ih (j+1) (w+1) (by omega)
    rw [pow_succ _ j] at a b
    rw [pow_succ _ w] at b
    rw [pow_succ _ n]
    linarith

set_option exponentiation.threshold 500 in
theorem treintaSeis {w : ℕ} (h : w≤16) :
    10^18 * salidas 36 16 w 373 < 4377*2^373 := by
  have d := (global 36 16 w 373 (by decide)).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))
  have e : 10^18 * 3^16 < 4377*(3^36*2^16) := by decide +kernel
  apply Nat.lt_of_mul_lt_mul_left (a:=3^36*2^16)
  have b:=Nat.mul_le_mul_left (10^18) d
  have a:=Nat.mul_lt_mul_of_pos_right e (by exact Nat.pow_pos (by decide : 0<2) : 0<2^373)
  exact lt_of_le_of_lt (by simpa only [mul_assoc, mul_left_comm, mul_comm] using b)
    (by simpa only [mul_assoc, mul_left_comm, mul_comm] using a)

#print axioms tabla
#print axioms cruce
#print axioms global
#print axioms treintaSeis
end CodexBAltura
