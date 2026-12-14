/- Desde t=4096, una parte del ahorro absorbe 49 S². El resto
   equivale al menos a un paso de exponente por cada siete unidades de t. -/
import RaizGiros
namespace Camaleonas
open Real

theorem alfa_superior : alfaGiro≤8/5 := by
  obtain ⟨hi,_,_,hv⟩ := bandas_log
  unfold alfaGiro
  rw [div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
  linarith

theorem potencia_inicio : 196*((4096:ℝ)+1)^4≤(101/100:ℝ)^4096 := by
  have ht : (2:ℝ)^14≤(101/100:ℝ)^1024 := by
    have h : (2:ℕ)^14*100^1024≤101^1024 := by decide +kernel
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact_mod_cast h
  rw [show 4096=1024*4 from rfl,pow_mul]
  exact le_trans (by norm_num : 196*((4096:ℝ)+1)^4≤((2:ℝ)^14)^4) (pow_le_pow_left₀ (by positivity) ht 4)

theorem absorber_cuarta (t : ℕ) (ht : 4096≤t) :
    196*((t:ℝ)+1)^4≤(101/100:ℝ)^t := by
  induction t,ht using Nat.le_induction with
  | base => exact_mod_cast potencia_inicio
  | succ t ht ih =>
    have hu : ((t:ℝ)+1)+1≤((t:ℝ)+1)*(1001/1000) := by
      linarith [show (4096:ℝ)≤t by exact_mod_cast ht]
    have hv := pow_le_pow_left₀ (by positivity) hu 4
    rw [mul_pow] at hv
    have hw := hv.trans (mul_le_mul_of_nonneg_left
      (by norm_num : (1001/1000:ℝ)^4≤101/100) (by positivity))
    rw [Nat.cast_succ,pow_succ]
    apply (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ)≤196)).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ih (by norm_num)

theorem intervalo_raiz (S : ℕ) :
    2*(Nat.sqrt (S/2))^2≤S ∧ S<2*(Nat.sqrt (S/2)+1)^2 := by
  have hu := Nat.sqrt_le (S/2)
  have hv := Nat.lt_succ_sqrt (S/2)
  rw [Nat.succ_eq_add_one] at hv
  simp only [pow_two]
  omega

theorem absorber_cuadrado {S t : ℕ} (ht : 4096≤t) (hu : S<2*(t+1)^2) :
    49*(S:ℝ)^2≤(101/100:ℝ)^t := by
  have hs : (S:ℝ)≤2*((t:ℝ)+1)^2 := by exact_mod_cast hu.le
  have hv := pow_le_pow_left₀ (Nat.cast_nonneg S) hs 2
  apply le_trans _ (absorber_cuarta t ht)
  linarith only [hv]

theorem absorber_raiz {S n t : ℕ} (ht : 4096≤t) (hu : S<2*(t+1)^2)
    (hp : (n:ℝ)*(13/12:ℝ)^t≤49*(S:ℝ)^2*alfaGiro^S) :
    (n:ℝ)*(325/303:ℝ)^t≤alfaGiro^S := by
  have ha := alfa_positiva
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(101/100:ℝ)^t by positivity)
  rw [mul_left_comm,←mul_pow,show (101/100:ℝ)*(325/303)=13/12 by norm_num]
  exact hp.trans (mul_le_mul_of_nonneg_right (absorber_cuadrado ht hu) (by positivity))

#print axioms absorber_cuarta
#print axioms intervalo_raiz
#print axioms absorber_raiz
end Camaleonas
