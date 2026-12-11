import VicunasCorte
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VicunasCosteRacional
open VicunasMenores

/-- Trasladar el tramo firmado conserva el aditivo al multiplicarlo por q. -/
theorem corte_escalado (g c d r q U V : ℚ) (ganancia : g*V=U)
    (firma : g*(-d)+c = -1) :
    g*((r+q)*V-q*d)+q*c = U*(r+q)-q := by
  calc
    _ = (g*V)*(r+q)+q*(g*(-d)+c) := by ring
    _ = _ := by rw [ganancia, firma]; ring

/-- Todo numerador de origen positivo que pueda mejorar entra en la caja finita. -/
theorem caja (a r q d C O E V R : ℚ) (hq : 0<q) (hd : 0<d) (hC : 0≤C)
    (hO : 0<O) (hE : 0<E) (ecuacion : O*a+q*C = E*((r+q)*V-q*d))
    (razon : E*V=O*R) : a<(r+q)*R := by
  have h : O*a < O*((r+q)*R) := by
    calc
      _ ≤ O*a+q*C := by linarith [mul_nonneg hq.le hC]
      _ = E*((r+q)*V-q*d) := ecuacion
      _ < (r+q)*(E*V) := by nlinarith [mul_pos hE (mul_pos hq hd)]
      _ = _ := by rw [razon]; ring
  by_contra! hc
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hc hO.le)) h

theorem componer (i j n : ℕ) : I (i+j) n = I j (I i n) := by
  induction i generalizing n with
  | zero => simp [I]
  | succ i ih => simpa only [Nat.succ_add, I] using ih (T n)

theorem potencia (k : ℕ) : I k (2^k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have mitad : T (2^k*2) = 2^k := by unfold T; split <;> omega
    simpa only [pow_succ, I, mitad] using ih

theorem familia_convergente (B k u : ℕ) (hu : 0<u) (ecuacion : 3^B*u=2^k+1) :
    I (B+k) (2^B*u-1) = 1 := by
  rw [componer, (racha_construida B u hu).1, ecuacion, Nat.add_sub_cancel]
  exact potencia k

end VicunasCosteRacional

#print axioms VicunasCosteRacional.corte_escalado
#print axioms VicunasCosteRacional.caja
#print axioms VicunasCosteRacional.familia_convergente
