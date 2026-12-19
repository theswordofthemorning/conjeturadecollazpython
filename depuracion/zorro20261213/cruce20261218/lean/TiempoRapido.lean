import CuentaRapida

/-!
  En s=2r aparecen los dos coeficientes críticos a la vez.
  Cada bit adicional paga al menos siete pasos clásicos o
  dos acelerados. Se compara el coste con el mismo cociente.
-/
namespace Rapidez
open Finset Ratón.Flexible
variable {a b c d e i j k r s t x y z n u v N L H K : ℕ}
local notation "U" => (10000000:ℕ)
local notation "W" => (1000000:ℕ)
local notation "A" => (24082246:ℕ)
local notation "B" => (17411012:ℕ)
noncomputable section
open CollatzPosDens CollatzLocal
open scoped Classical
variable {S : Finset ℕ} {V : ℕ → Prop}
open FourRoute CollatzPosDens.Level.FixedTime
open Real

theorem pagos (hx : 0<x) (hy : 0<y) (hr : 2*r≤s) (h : 2^(s+t)*y ≤ 3^r*x) :
    (r:ℝ)+2*t ≤ 3.47606*log ((x:ℝ)/y) ∧
    (r:ℝ)+s+7*t ≤ 10.42818*log ((x:ℝ)/y) := by
  have hl := log_le_log (by positivity : (0:ℝ)<2^(s+t)*y)
    (show (2:ℝ)^(s+t)*y ≤ 3^r*x by exact_mod_cast h)
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity),
    log_pow,Nat.cast_add] at hl
  rw [log_div (by positivity) (by positivity)]
  have h2 := mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (by positivity : (0:ℝ) ≤ s+(t:ℝ))
  have h3 := mul_le_mul_of_nonneg_left log_three_lt_d9.le (Nat.cast_nonneg (α:=ℝ) r)
  have hs : 2*(r:ℝ)≤s := by exact_mod_cast hr
  constructor <;> linarith only [hl,h2,h3,hs,Nat.cast_nonneg (α:=ℝ) t,Nat.cast_nonneg (α:=ℝ) r]

theorem altura (h : Nodo a x r s c) : 2^s*(a-1)≤3^r*(x-1) := by
  have hp := h.impar.pos
  have hl := (Nat.le_mul_of_pos_right (3^r) (Nat.two_pow_pos (s-2*r)))
  have hu := h.ancho.1
  rw [Nat.mul_sub (3^r),Nat.mul_one]
  omega

theorem escala (h : Nodo a x r s c) :
    (r:ℝ) ≤ 3.47606*log (((x-1:ℕ):ℝ)/(a-1:ℕ)) ∧
    (r:ℝ)+s ≤ 10.42818*log (((x-1:ℕ):ℝ)/(a-1:ℕ)) := by
  have ha : 0<a-1 := by have := h.inicio;omega
  have hf := altura h
  have hx : 0<x-1 := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hf)
  have hh := pagos hx ha (by have := h.bits;omega) (t:=0) hf
  simpa using hh

theorem absoluto (h : Nodo a x r s c) :
    (r:ℝ) ≤ 3.47606*log x ∧ (r:ℝ)+s ≤ 10.42818*log x := by
  have hl : 2^s*1 ≤ 3^r*x := by
    refine (Nat.mul_le_mul_left _ (by have := h.inicio;omega : 1≤a-1)).trans ?_
    exact (Nat.le_add_right ..).trans h.ancho.1
  simpa only [Nat.cast_zero,Nat.cast_one,mul_zero,add_zero,div_one] using
    pagos h.impar.pos (by decide : 0<1) (by have := h.bits;omega) (t:=0) hl

theorem interior (h : Nodo a x r s c) (hi : 2^s<2^(5*k)*3^r) : x<2^(5*k)*a := by
  apply Nat.lt_of_mul_lt_mul_left (a:=3^r)
  rw [←Nat.mul_assoc, Nat.mul_comm (3^r) (2^(5*k))]
  exact h.ancho.2.trans_lt (Nat.mul_lt_mul_of_pos_right hi (by have := h.inicio;omega))

#print axioms pagos
#print axioms altura
#print axioms escala
#print axioms absoluto
#print axioms interior
end
end Rapidez
