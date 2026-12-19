import EspejoCoste
import EnergiaFina

/-!
  El precio de una banda depende de la precisión menos 30125.
  Adaptación de la factorización Energy de R. Banthia, con reflexión
  de los costes de las cabezas y una traslación en el denominador.
-/
namespace Capas.Energia
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Five CollatzLocal.Five.LateBands
open CollatzPosDens CollatzPosDens.Level.FixedTime
variable {m n : ℕ}

theorem reflejada (hn : 92000 ≤ n) (hw : n ≤ m + 5000) :
    (∑ d ∈ counts n, (1000/((m+1-d : ℕ):ℝ))^5) ≤
      2.835*Real.sqrt ((n:ℝ)*Real.log n) *
      (1.19*(1000/(0.2075*((n:ℝ)-24100)))^5) := by
  have h := sum_le_sum (s:=counts n) (fun _ hd => termino hn hw hd)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,
    parejas (f:=fun d => (1000/((m+1-d : ℕ):ℝ))^5) hn] at h
  have hp : (92000:ℝ) ≤ n := by exact_mod_cast hn
  have ha : (0:ℝ)<(n:ℝ)-24100 := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (tamano hn)
    (by positivity : (0:ℝ) ≤ 1.19*(1000/(0.2075*((n:ℝ)-24100)))^5))
  linarith only [h]

theorem desplaza {x : ℝ} (hx : 92000 ≤ x) :
    x*(x-30125)^4 ≤ (x-24100)^5 := by
  let y := x - 30125
  have hp : 0<y := by unfold y; linarith
  have he : (x-24100)^5 - x*(x-30125)^4 =
      10*6025^2*y^3+10*6025^3*y^2+5*6025^4*y+6025^5 := by unfold y; ring
  rw [← sub_nonneg,he]
  positivity

theorem potencia {x : ℝ} (hx : 92000 ≤ x) :
    0.00001^2 * (2.835*Real.sqrt (x*Real.log x) *
        (1.19*(1000/(0.2075*(x-24100)))^5)) *
      (8*Real.log x) ≤ (30100/(x-30125)^2)^2 := by
  have hp : 0 < x := by linarith
  have ha : 0 < x-30125 := by linarith
  have hb : 0 < x-24100 := by linarith
  have hl : 0 ≤ Real.log x := by linarith only [log_min hx]
  have hs : Real.sqrt (x*Real.log x)*Real.log x ≤ 0.129*x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (log_cubo hx) hp.le,sq_nonneg x]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hs (pow_nonneg ha.le 4),desplaza hx,pow_pos hb 5]

theorem energia (hn : 92000 ≤ n) (hw : n ≤ m+5000) :
    ((0.00001:ℝ)^2 * ∑ d ∈ counts n, (1000/((m+1-d : ℕ):ℝ))^5) *
      (∑ d ∈ counts n, residueAvg n (fun y => headDensity n (headLen n) (kept n) d y ^ 2)) ≤
        (30100 / ((n:ℝ)-30125)^2)^2 := by
  refine (mul_le_mul_of_nonneg_left (colision hn)
    (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => by positivity))).trans ?_
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (reflejada hn hw) (sq_nonneg _))
    (mul_nonneg (by norm_num) (Real.log_natCast_nonneg n))).trans
      (potencia (by exact_mod_cast hn))

#print axioms reflejada
#print axioms desplaza
#print axioms potencia
#print axioms energia
end Capas.Energia
