import CostoInicial

/-! La recarga al avanzar un paso se cubre con una corrección de grado
  cuatro dividida por el tiempo transcurrido más un desplazamiento fijo. -/
namespace Listas
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open scoped Classical
noncomputable section
variable {p q r : Pt} {x t : ℝ} {k n : ℕ}

def factor (t : ℝ) := 1+0.001/t
def cuota (t : ℝ) (p q r : Pt) := 0.025*F p q r/t
def peso (n : ℕ) := ∏ k ∈ range n, factor k

theorem factor_uno (h : 0≤t) : 1 ≤ factor t := le_add_of_nonneg_right (by positivity)
theorem factor_pos (h : 0≤t) : 0 < factor t := zero_lt_one.trans_le (factor_uno h)

theorem peso_pos (n : ℕ) : 0 < peso n :=
  prod_pos (fun i _ => factor_pos (Nat.cast_nonneg i))

theorem crece (n : ℕ) : peso (n+1) = peso n*factor n := prod_range_succ _ _

set_option exponentiation.threshold 1100 in
theorem potencia (n : ℕ) : (n:ℝ) ≤ peso n^1000 := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact pow_nonneg (peso_pos 0).le _
  | succ n ih =>
    rw [crece,mul_pow,Nat.cast_succ]
    rcases Nat.eq_zero_or_pos n with e|e
    · simp [e,peso,factor]
    have hp : (0:ℝ)<n := by exact_mod_cast e
    have hl := one_add_mul_le_pow (le_trans (by norm_num) (by positivity : (0:ℝ) ≤ 0.001/n) : (-2:ℝ) ≤ 0.001/n) 1000
    have hv : (n:ℝ)+1 ≤ n*(factor n)^1000 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hp.le)
      push_cast
      field_simp
      linarith
    exact hv.trans (mul_le_mul_of_nonneg_right ih (pow_nonneg (factor_pos hp.le).le _))

theorem coef_t (ht : 100≤t) : factor t*(t+1) ≤ t+1.002 := by
  have hp : 0<t := by linarith
  unfold factor
  field_simp
  linarith

theorem coef_F (ht : 100≤t) :
    factor t/(t+1) ≤ 1/t-0.98/t^2 := by
  have hp : 0<t := by linarith
  unfold factor
  field_simp
  linarith

theorem intereses {v R : ℝ} (ht : K≤t) (hr : 0 ≤ R)
    (h : v ≤ 150*S p q r+K*(1+R)) :
    factor t*(v-4-R) ≤ v-4-R+0.15*(S p q r/t)+0.001*(1+R) := by
  have hp : 0<t := lt_of_lt_of_le (by norm_num) (K_grande.trans ht)
  have hl := mul_le_mul_of_nonneg_right ht (add_nonneg zero_le_one hr)
  unfold factor
  field_simp
  linarith only [h,hr,hl]

theorem recargo (ht : 100≤t) (p q r : Pt) :
    factor t * (0.025*(F p q r+6*S p q r+3)/(t+1)) ≤
      cuota t p q r + 0.15*(S p q r/t) - 0.0245*(F p q r/t^2)+0.001 := by
  have hp : 0<t := by linarith
  have ha := mul_le_mul_of_nonneg_left (coef_F ht)
    (by linarith only [Fpos p q r,Spos p q r] : 0 ≤ 0.025*(F p q r+6*S p q r+3))
  rw [mul_comm,div_mul_eq_mul_div,mul_div_assoc]
  refine ha.trans ?_
  unfold cuota
  field_simp
  linarith only [Spos p q r,mul_le_mul_of_nonneg_right ht hp.le,hp]

theorem cuadrado (ht : 0<t) (g : ℕ) :
    0.30*((g:ℝ)^2/t)-0.0245*((g:ℝ)^4/t^2) ≤ 0.92 := by
  field_simp
  linarith only [sq_nonneg (49*(g:ℝ)^2-300*t),sq_nonneg t]

theorem consume (ht : 0<t) (p q r : Pt) :
    0.30*(S p q r/t)-0.0245*(F p q r/t^2) ≤ 2.76 := by
  simp only [S,F,suma,add_div]
  linarith only [cuadrado ht (gap p q),cuadrado ht (gap q r),cuadrado ht (gap r p)]

theorem conjunto {v R : ℝ} (ht : K≤t) (hr : 0 ≤ R)
    (h : v ≤ 150*S p q r+K*(1+R)) :
    factor t*((t+1)+(v-4-R)+0.025*(F p q r+6*S p q r+3)/(t+1)) ≤
      t+v+cuota t p q r := by
  have hh := K_grande.trans ht
  rw [mul_add,mul_add]
  linarith only [coef_t hh,intereses ht hr h,recargo hh p q r,hr,
    consume (lt_of_lt_of_le (by norm_num) hh) p q r]

end
#print axioms peso_pos
#print axioms potencia
#print axioms coef_F
#print axioms intereses
#print axioms recargo
#print axioms consume
#print axioms conjunto
end Listas
