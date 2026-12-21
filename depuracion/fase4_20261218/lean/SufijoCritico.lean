import VentanaCritica

/- El peso que se añade al sufijo compensa el corte en un máximo.
   Su media sobre una palabra completa será exactamente 1. -/
namespace Visitas
open Salidas Reinicios Real Finset
noncomputable section
set_option exponentiation.threshold 12000
variable {q h x : ℕ}

def sesgo (h x : ℕ) : ℝ := (17/10:ℝ)^peso h x / (27/20:ℝ)^h

theorem sesgo_pos (h x : ℕ) : 0 < sesgo h x := by unfold sesgo; positivity

theorem sesgo_paso (h x : ℕ) :
    sesgo (h+1) x = (17/10:ℝ)^(x%2)/(27/20) * sesgo h (T x) := by
  rw [sesgo,sesgo,peso,pow_add,pow_succ']
  ring

theorem minimo_peso (e : perdida h x ≤ 0) : 6309*h ≤ 10000*peso h x := by
  have p := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) e
  rw [razon,rpow_zero,div_le_iff₀ (by positivity),one_mul] at p
  have g : 2^h ≤ 3^peso h x := by exact_mod_cast p
  have u : (3:ℕ)^6309 ≤ 2^10000 := by decide +kernel
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [Nat.mul_comm 6309 h,pow_mul,pow_mul]
  apply (Nat.pow_le_pow_left g 6309).trans
  rw [←pow_mul,Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left u _

def raiz20 := (2:ℝ)^((1:ℝ)/20)

theorem raiz20_pos : 0<raiz20 := by unfold raiz20; positivity

theorem inclinacion : (raiz20*(27/20:ℝ))^10000 ≤ (17/10:ℝ)^6309 := by
  have a : raiz20^10000 = (2:ℝ)^500 := by
    rw [raiz20,←rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
        show (1/20:ℝ)*↑(10000:ℕ) = ↑(500:ℕ) by norm_num,rpow_natCast]
  have g : (2:ℕ)^500 * 27^10000 * 10^6309 ≤ 17^6309 * 20^10000 := by decide +kernel
  rw [mul_pow,a,div_pow,div_pow,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast g

theorem compensa (e : perdida h x ≤ 0) :
    (2:ℝ)^((1:ℝ)/20*h) ≤ sesgo h x := by
  rw [rpow_mul_natCast (by norm_num : (0:ℝ)≤2),sesgo,le_div_iff₀ (by positivity),←mul_pow]
  have v := raiz20_pos
  change (raiz20*(27/20:ℝ))^h ≤ _
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 10000≠0 by decide)).mp
  rw [←pow_mul,←pow_mul,Nat.mul_comm h,Nat.mul_comm (peso h x),pow_mul]
  apply (pow_le_pow_left₀ (by positivity) inclinacion h).trans
  rw [←pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (minimo_peso e)

theorem cola_pico (p : Pico (q+h) q x) : perdida h (iterar q x) ≤ 0 := by
  have e := p.2 _ le_rfl
  rw [junta] at e
  linarith only [e]

theorem compensa_pico (p : Pico (q+h) q x) (a : Regla) :
    (2:ℝ)^(a.t*a.p*h) ≤ sesgo h (iterar q x) := by
  apply le_trans _ (compensa (cola_pico p))
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  rw [mul_comm a.t]
  exact mul_le_mul_of_nonneg_right a.tope (Nat.cast_nonneg h)

end
end Visitas

#print axioms Visitas.minimo_peso
#print axioms Visitas.inclinacion
#print axioms Visitas.compensa_pico
