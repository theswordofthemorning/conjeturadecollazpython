/- Contar la altura que entra y sale de cada tramo. La traslación
   x ↦ x+1 da -1 ≤ z(t+1)-z(t) ≤ β con igualdad superior en los impares. -/
import AhorroCuadratico
namespace Camaleonas.Entradas
open Salidas Huecos Real Finset

noncomputable def z (x t : ℕ) : ℝ := log ((iterar t x:ℝ)+1)/log 2

theorem z_pos (x t : ℕ) : 0≤z x t :=
  div_nonneg (log_nonneg (by simp)) (log_pos (by norm_num)).le

theorem z_paso (x t : ℕ) :
    z x t-1≤z x (t+1) ∧ z x (t+1)≤z x t+beta := by
  let u := iterar t x
  have ha : (u:ℝ)+1≤2*((T u:ℝ)+1) := by
    exact_mod_cast (show u+1≤2*(T u+1) by unfold T; split <;> omega)
  have hb : 2*((T u:ℝ)+1)≤3*((u:ℝ)+1) := by
    exact_mod_cast (show 2*(T u+1)≤3*(u+1) by unfold T; split <;> omega)
  have hl := Real.log_le_log (by positivity) ha
  have hu := Real.log_le_log (by positivity) hb
  rw [Real.log_mul (by norm_num) (by positivity)] at hl hu
  rw [Real.log_mul (by norm_num) (by positivity)] at hu
  unfold z beta
  rw [sumar]
  change log ((u:ℝ)+1)/log 2-1 ≤ log ((T u:ℝ)+1)/log 2 ∧
    log ((T u:ℝ)+1)/log 2 ≤ log ((u:ℝ)+1)/log 2 + (log 3/log 2-1)
  have hd : 0<log 2 := log_pos (by norm_num)
  constructor <;> field_simp <;> linarith

theorem z_inicial {x u r : ℕ} (hu : 2^r < iterar u x+1) : (r:ℝ)≤z x u := by
  have hv : (2:ℝ)^r < (iterar u x:ℝ)+1 := by exact_mod_cast hu
  have hh := Real.log_le_log (by positivity) hv.le
  rw [Real.log_pow] at hh
  exact (le_div_iff₀ (log_pos (by norm_num))).mpr hh

noncomputable def aporte (z y v w : ℝ) :=
  (1+beta)*(2*z+beta)*v^2 + z^2*v^2-y^2*w^2 - y^2*(v^2-w^2)/2

noncomputable def saldo (r z v : ℝ) := 2*r*(z-r)*v^2

theorem paso {z y v w s : ℝ} (hs : s+1≤z) (hi : z-1≤y) (hu : y≤z+beta)
    (hw : 0≤w) (hv : w≤v) :
    (2+beta)*(2*s+1)*v^2+saldo (s+1) z v ≤ aporte z y v w+saldo s y w := by
  have hh : (y-s)^2≤(z+beta-s)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have ht := mul_le_mul_of_nonneg_right hh (sq_nonneg v)
  have hd := mul_nonneg (sq_nonneg (y-2*s)) (sub_nonneg.mpr (pow_le_pow_left₀ hw hv 2))
  unfold aporte saldo
  linarith only [ht,hd]

theorem aporte_pos {z y v w : ℝ} (hz : 0≤z) (hy : 0≤y) (hu : y≤z+beta)
    (hw : 0≤w) (hv : w≤v) : 0≤aporte z y v w := by
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hu 2) (sq_nonneg v)
  have hd := mul_nonneg (sq_nonneg y) (sub_nonneg.mpr (pow_le_pow_left₀ hw hv 2))
  have hh := mul_nonneg (show 0≤2*z+beta by linarith [beta_pos]) (sq_nonneg v)
  unfold aporte
  linarith only [ht,hd,hh]

#print axioms z_pos
#print axioms z_paso
#print axioms z_inicial
#print axioms paso
#print axioms aporte_pos
end Camaleonas.Entradas
