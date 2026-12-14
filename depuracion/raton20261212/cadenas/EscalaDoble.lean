/- El plazo previo para orden al menos 2a deja margen para absorber
   un factor lineal en la distancia. -/
import RetornoDoble
namespace Camaleonas.Doble
open Salidas Real CadenaDeCortes
variable {n h a x s J : ℕ}

theorem cambiar_base (ha : 2≤a) (s : ℕ) :
    (s:ℝ)*alfaGiro^(s/(2*a)) ≤ 10*a*(7/5:ℝ)^(s/a) := by
  let k := s/(2*a)
  have hk : 2*k≤s/a := by
    apply (Nat.le_div_iff_mul_le (show 0<a by omega)).mpr
    rw [show 2*k*a=2*a*k by ring]
    exact Nat.mul_div_le _ _
  have hs : (s:ℝ)≤2*a*(k+1:ℝ) := by
    have h1 : s<2*a*(k+1) := by
      rw [Nat.mul_succ]
      have := Nat.mod_lt s (show 0<2*a by omega)
      have := Nat.div_add_mod s (2*a)
      unfold k
      omega
    exact_mod_cast h1.le
  have hw : alfaGiro≤8/5 := by
    obtain ⟨h1,h2,h3,h4⟩ := bandas_log
    rw [alfaGiro,div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
    linarith
  have hb : (k:ℝ)+1 ≤ 5*(6/5:ℝ)^k := by
    have hi := one_add_mul_le_pow (by norm_num : (-2:ℝ)≤1/5) k
    rw [show (1:ℝ)+1/5=6/5 by norm_num] at hi
    linarith
  have ht : (s:ℝ)≤10*a*(6/5:ℝ)^k := by
    linarith only [hs,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) a)]
  have hα := show 0≤alfaGiro by linarith [banda_alfa.1]
  have hy : (6/5:ℝ)*alfaGiro≤(7/5:ℝ)^2 := by linarith
  apply le_trans (mul_le_mul_of_nonneg_right ht (pow_nonneg hα k))
  rw [mul_assoc,←mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hz := pow_le_pow_left₀ (by positivity) hy k
  rw [←pow_mul] at hz
  exact hz.trans (pow_le_pow_right₀ (by norm_num) hk)

def otroCoste (a J : ℕ) := 10*a*Movil.constante (2*a) J

theorem largo (he : Estimacion (3*(2*a)^2) (8*(3*(2*a)^2)) J)
    (hR : CotaRhin) (hc : CicloPropio n x) (hh : 0<h) (hu : h<n)
    (hs : desacuerdos n x (iterar h x)≤s) (hp : 82≤s) (ha : 2≤a)
    (ho : ∀ u, 0<u → u<2*a → ¬ n∣u*h) :
    (n:ℝ)≤(otroCoste a J:ℝ)*s*(7/5:ℝ)^(s/a) := by
  have hi := Movil.orden he hR hc hh hu hs hp (by omega) ho
  have ht := mul_le_mul_of_nonneg_left (cambiar_base ha s)
    (show (0:ℝ)≤(Movil.constante (2*a) J:ℝ)*s by positivity)
  unfold otroCoste
  push_cast
  linarith only [hi,ht]

#print axioms cambiar_base
#print axioms largo
end Camaleonas.Doble
