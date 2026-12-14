/- Estimaciones finitas de pesos para el paso a frecuencias. -/
import RelojImpar
namespace Camaleonas.Entradas
open Salidas Huecos Repeticiones Finset Real
variable {b t n x : ℕ}

noncomputable def w (b t : ℕ) : ℝ := 1/((b:ℝ)+t)

theorem w_pos (hb : 0<b) (t : ℕ) : 0<w b t := by unfold w; positivity
theorem w_mono (hb : 0<b) : Antitone (w b) := by
  intro i j hh
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem w_uno (hb : 0<b) (t : ℕ) : w b t≤1 := by
  have h : (1:ℝ)≤(b:ℝ)+t := by exact_mod_cast (show 1≤b+t by omega)
  exact (one_div_le_one_div_of_le (by norm_num) h).trans (by norm_num)

theorem w_diferencia (hb : 0<b) (t : ℕ) :
    w b t-w b (t+1)=w b t*w b (t+1) := by
  unfold w
  push_cast
  field_simp
  ring

theorem w_cuadrado (hb : 0<b) (t : ℕ) :
    (w b (t+1))^2≤w b t-w b (t+1) := by
  rw [w_diferencia hb,sq]
  exact mul_le_mul_of_nonneg_right (w_mono hb (Nat.le_succ _)) (w_pos hb _).le

theorem w_cubo (hb : 0<b) (t : ℕ) :
    (w b (t+1))^3≤((w b t)^2-(w b (t+1))^2)/2 := by
  have hv := mul_le_mul_of_nonneg_right (w_cuadrado hb t) (w_pos hb (t+1)).le
  nlinarith only [hv,sq_nonneg (w b t-w b (t+1))]

theorem w_dos (hb : 0<b) (n : ℕ) : (∑ t ∈ range n, (w b t)^2)≤2 := by
  have hh := sum_le_sum (s:=range n) (fun t _ => w_cuadrado hb t)
  rw [sum_range_sub'] at hh
  have ht := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ n))
    (f:=fun t => (w b t)^2) (fun i _ _ => sq_nonneg _)
  rw [sum_range_succ'] at ht
  have hv := pow_le_pow_left₀ (w_pos hb 0).le (w_uno hb 0) 2
  linarith [w_uno hb 0,w_pos hb n]

theorem frontera (hb : 0<b) (hx : x<2^b) :
    extremo x (w b) 0≤1 ∧ z x 0*w b 0≤1 := by
  have hz : z x 0≤b := by
    have hv := Real.log_le_log (by positivity : 0<(x:ℝ)+1)
      (show (x:ℝ)+1≤2^b by exact_mod_cast (show x+1≤2^b by omega))
    rw [log_pow] at hv
    exact (div_le_iff₀ (log_pos (by norm_num))).mpr hv
  have hw : z x 0*w b 0≤1 := by
    rw [w,Nat.cast_zero,add_zero,mul_one_div,div_le_iff₀ (by positivity),one_mul]
    exact hz
  refine ⟨?_,hw⟩
  unfold extremo
  rw [←mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg (z_pos _ _) (w_pos hb _).le) hw 2).trans (by norm_num)

#print axioms w_diferencia
#print axioms w_cubo
#print axioms w_dos
#print axioms frontera
end Camaleonas.Entradas
