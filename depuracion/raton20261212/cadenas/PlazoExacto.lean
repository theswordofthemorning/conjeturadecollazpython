/- La base log₂ 3 se conserva redondeando hacia arriba en cada corte.
   El coste acumulado de los redondeos cabe en dos bits iniciales. -/
import DesplazamientoUno
namespace Camaleonas.Movil
open Salidas Real
variable {x y b s n : ℕ}

theorem exacto_bits (b : ℕ) :
    3*b≤2*((3^b:ℕ).log2+1) ∧ (((3^b:ℕ).log2+1:ℕ):ℝ)+2≤alfaGiro*(b+2) := by
  let k := (3^b:ℕ).log2
  have hv := Nat.log2_self_le (by positivity : (3^b:ℕ)≠0)
  have hu : (2:ℝ)^k≤3^b := by exact_mod_cast hv
  have ht := log_le_log (by positivity) hu
  rw [log_pow,log_pow] at ht
  have hl : (k:ℝ)≤alfaGiro*b := by
    rw [mul_comm,alfaGiro,←mul_div_assoc,le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
    exact ht
  constructor
  · have hw := Nat.pow_le_pow_left (by decide : 2^3≤3^2) b
    rw [←pow_mul,←pow_mul,mul_comm 2 b,pow_mul 3 b] at hw
    have he := hw.trans (Nat.pow_le_pow_left (Nat.lt_log2_self.le : 3^b≤2^(k+1)) 2)
    rw [←pow_mul,mul_comm (k+1)] at he
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp he
  · change ((↑(k+1):ℝ)+2≤_)
    push_cast
    linarith [banda_alfa.1]

theorem siguiente (hx : x<2^b) : iterar b x<2^((3^b:ℕ).log2+1) := by
  have ht := (altura_desde_par b x).trans (Nat.mul_le_mul_left _ (show x+1≤2^b by omega))
  rw [mul_comm (3^b)] at ht
  have hl := Nat.le_of_mul_le_mul_left ht (by positivity)
  exact (Nat.le_of_succ_le hl).trans_lt Nat.lt_log2_self

theorem plazo (hx : x<2^b) (hy : y<2^b) (hs : desacuerdos n x y≤s)
    (hn : iterar n x≠iterar n y) :
    (n:ℝ)+2*(b+2)≤3*(b+2)*alfaGiro^s := by
  have ha := banda_alfa.1
  induction s generalizing x y n b with
  | zero =>
    have hh := plazo_desacuerdos hx hy hs hn
    rw [plazoD] at hh
    rw [pow_zero]
    linarith [show (n:ℝ)<b by exact_mod_cast hh]
  | succ s ih =>
    by_cases hl : n<b
    · have hw := mul_le_mul_of_nonneg_left
        (one_le_pow₀ (by linarith : 1≤alfaGiro) (n:=s+1)) (by positivity : (0:ℝ)≤3*(b+2))
      linarith [show (n:ℝ)<b by exact_mod_cast hl]
    have he : b+(n-b)=n := by omega
    have hd := desacuerdos_suma b (n-b) x y
    rw [he] at hd
    have hp : 0<desacuerdos b x y := Nat.pos_of_ne_zero fun hz =>
      hn (by rw [igualdad_inicial hx hy hz])
    have hv := ih (n:=n-b) (siguiente hx) (siguiente hy) (by omega)
      (by rw [←sumar,←sumar,he]; exact hn)
    obtain ⟨hw,hu⟩ := exacto_bits b
    have hf := mul_le_mul_of_nonneg_right hu
      (show 0≤alfaGiro^s from pow_nonneg (by linarith) _)
    have hw' : 3*(b:ℝ)≤2*↑((3^b:ℕ).log2+1) := by exact_mod_cast hw
    rw [Nat.cast_sub (by omega : b≤n)] at hv
    rw [pow_succ]
    linarith only [hv,hf,hw']

#print axioms plazo
end Camaleonas.Movil
