import Reinicios
import PuenteFases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
  Una comparación por longitud y número de impares. Los orígenes
  pueden diferir y las paridades no tienen que coincidir en orden.
-/
namespace EntreMapas
open Salidas
open PuenteFases (F)

def cinco (x : ℕ) : ℕ := if x%2 = 0 then x/2 else (5*x+1)/2

def viaje (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => viaje f k (f x)

def cuenta (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => x%2 + cuenta f k (f x)

variable {x y k a : ℕ}

theorem coincide (x k : ℕ) :
    viaje T k x = iterar k x ∧ cuenta T k x = Reinicios.peso k x := by
  induction k generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    exact ⟨(ih (T x)).1, congrArg (x%2 + ·) (ih (T x)).2⟩

theorem techo (f : ℕ → ℕ) (h : ∀ n, 0 < n → 0 < f n ∧ 2*f n ≤ a^(n%2)*n)
    (k : ℕ) (hx : 0 < x) :
    2^k * viaje f k x ≤ a^(cuenta f k x)*x := by
  induction k generalizing x with
  | zero => simp [viaje, cuenta]
  | succ k ih =>
    rw [viaje, cuenta, pow_succ, pow_add]
    obtain ⟨hp,hp'⟩ := h x hx
    calc
      _ = 2 * (2^k * viaje f k (f x)) := by ring
      _ ≤ 2 * (a^(cuenta f k (f x)) * f x) := Nat.mul_le_mul_left _ (ih hp)
      _ = a^(cuenta f k (f x)) * (2*f x) := by ring
      _ ≤ a^(cuenta f k (f x)) * (a^(x%2)*x) := Nat.mul_le_mul_left _ hp'
      _ = _ := by ring

theorem piso (f : ℕ → ℕ) (ha : 0 < a)
    (h : ∀ n, 0 < n → 0 < f n ∧ a^(n%2)*n + n%2 ≤ 2*f n)
    (k : ℕ) (hx : 0 < x) :
    a^(cuenta f k x)*x + cuenta f k x ≤ 2^k * viaje f k x := by
  induction k generalizing x with
  | zero => simp [viaje, cuenta]
  | succ k ih =>
    rw [viaje, cuenta, pow_succ, pow_add]
    obtain ⟨hp,hp'⟩ := h x hx
    have hh := Nat.mul_le_mul_left (a^(cuenta f k (f x))) hp'
    have h1 : 1 ≤ a^(cuenta f k (f x)) := Nat.pow_pos ha
    have h2 := Nat.mul_le_mul_right (x%2) h1
    have h3 := Nat.mul_le_mul_left 2 (ih hp)
    linarith only [hh,h2,h3,Nat.zero_le (cuenta f k (f x))]

theorem banda (k : ℕ) (hx : 0 < x) :
    3^(Reinicios.peso k x)*x + Reinicios.peso k x ≤ 2^k * iterar k x ∧
    2^k * iterar k x ≤ 4^(Reinicios.peso k x)*x := by
  rw [← (coincide x k).1, ← (coincide x k).2]
  constructor
  · apply piso T (by decide : 0 < 3) _ k hx
    intro n hn
    unfold T
    split
    · rename_i h
      rw [h, pow_zero]
      omega
    · rw [show n%2 = 1 by omega, pow_one]
      omega
  · apply techo T _ k hx
    intro n hn
    unfold T
    split
    · rename_i h
      rw [h, pow_zero]
      omega
    · rw [show n%2 = 1 by omega, pow_one]
      omega

theorem cinco_baja (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (pasos : Reinicios.peso k x = cuenta cinco k y)
    (baja : viaje cinco k y ≤ y) :
    5^(Reinicios.peso k x) < 2^k ∧ iterar k x < x := by
  have hd : 5^(Reinicios.peso k x) < 2^k := by
    rw [pasos]
    by_cases e : cuenta cinco k y = 0
    · rw [e, pow_zero]
      exact one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)
    have h : 5^(cuenta cinco k y)*y + cuenta cinco k y ≤ 2^k * viaje cinco k y := by
      apply piso cinco (by decide : 0 < 5) _ k hy
      intro n hn
      unfold cinco
      split
      · rename_i he
        rw [he,pow_zero]
        omega
      · rw [show n%2 = 1 by omega,pow_one]
        omega
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le
      (show 5^(cuenta cinco k y)*y < 2^k*viaje cinco k y by omega)
      (Nat.mul_le_mul_left _ baja))
  have h4 : 4^(Reinicios.peso k x) < 2^k :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (by decide : 4 ≤ 5) _) hd
  exact ⟨hd,Nat.lt_of_mul_lt_mul_left
    (lt_of_le_of_lt (banda k hx).2 (Nat.mul_lt_mul_of_pos_right h4 hx))⟩

theorem menos_sube (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (pasos : Reinicios.peso k x = cuenta F k y)
    (sube : y ≤ viaje F k y) :
    2^k ≤ 3^(Reinicios.peso k x) ∧ x < iterar k x := by
  have hd : 2^k ≤ 3^(Reinicios.peso k x) := by
    rw [pasos]
    have h : 2^k * viaje F k y ≤ 3^(cuenta F k y)*y := by
      apply techo F _ k hy
      intro n hn
      unfold F
      split
      · rename_i he
        rw [he,pow_zero]
        omega
      · rw [show n%2 = 1 by omega,pow_one]
        omega
    exact Nat.le_of_mul_le_mul_right (le_trans (Nat.mul_le_mul_left _ sube) h) hy
  have h1 := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (show k ≠ 0 by omega)
  have h2 : 0 < Reinicios.peso k x := by
    by_contra! e
    rw [show Reinicios.peso k x = 0 by omega, pow_zero] at hd
    omega
  have h3 := (banda k hx).1
  exact ⟨hd,Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt
    (Nat.mul_le_mul_right x hd) (show 3^(Reinicios.peso k x)*x < 2^k * iterar k x by omega))⟩

#print axioms banda
#print axioms cinco_baja
#print axioms menos_sube
end EntreMapas
