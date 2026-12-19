import CriterioBloque
import Level.Descent.Base.CurveMax

/-!
  Pendiente 94/149 en los récords de paridad. El recuento de fechas no
  necesita el desplazamiento exacto, sólo una cota absoluta. Se conservan
  las identidades de Level/Descent/Density de R. Banthia (Apache-2.0).
-/
namespace Ritmo
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power
open scoped Classical
noncomputable section
variable {x z H t i k d m : ℕ}

abbrev Recordar := Low 94 149
abbrev Sigue (x : ℕ) := Above 94 149 (Nat.log 2 x) x
def paso : ℝ := 19999/20000
def tasa : ℝ := 0.96593625

set_option maxHeartbeats 1800000

theorem parametros : 0 < paso ∧ paso < 1 ∧ (3:ℝ)^94 ≤ (2*paso)^149 ∧
    0<tasa ∧ tasa<1 ∧ (1+(94:ℝ)/55)^149 ≤ (2*tasa)^149*(94/55)^94 ∧
    8*tasa^60<1 := by
  norm_num [paso,tasa]

theorem recta (h : 149*k ≤ 94*d) : (3:ℝ)^k / 2^d ≤ paso^d := by
  rw [div_le_iff₀ (by positivity),mul_comm,←mul_pow]
  apply le_of_pow_le_pow_left₀ (n:=149) (by decide)
    (pow_nonneg (mul_nonneg (by norm_num) parametros.1.le) _)
  rw [←pow_mul,mul_comm k,pow_right_comm (2*paso)]
  refine (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) h).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) parametros.2.2.1 _

theorem suave (h : Recordar x t) : gain x t ≤ 1 := by
  have hc := h.left (Nat.zero_le t)
  simp only [Nat.sub_zero,show advance x 0=x by rfl] at hc
  exact (recta hc).trans (pow_le_one₀ parametros.1.le parametros.2.1.le)

theorem redondeo (h : Recordar x t) :
    (advance x t:ℝ) ≤ gain x t*x + 5000 := by
  have ha : (∑ j ∈ range t, gain (advance x (t-j)) j) ≤ ∑ j ∈ range t, paso^j := by
    refine sum_le_sum fun j hj => recta ?_
    have he := h.left (Nat.sub_le t j)
    rwa [Nat.sub_sub_self (mem_range.mp hj).le] at he
  have hs : (∑ j ∈ range t, paso^j) ≤ 20000 := by
    rw [geom_sum_eq (ne_of_lt parametros.2.1)]
    have hp := pow_nonneg parametros.1.le t
    rw [div_le_iff_of_neg (by linarith only [parametros.2.1] : paso-1<0)]
    have hv : paso=19999/20000 := rfl
    linarith
  linarith only [centred x t,ha,hs,suave h]

theorem proyeccion (h : Recordar x t) : advance x t ≤ x+5000 := by
  have he := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) x) (suave h)
  exact_mod_cast (show (advance x t:ℝ) ≤ x+5000 by linarith only [he,redondeo h])

theorem reloj (hx : x < 2^H) (hz : 2^m+5000 ≤ advance x t) (h : Recordar x t) :
    200*(m+t) ≤ 317*oddCount x t+200*H := by
  have ha : (2:ℝ)^m+5000 ≤ advance x t := by exact_mod_cast hz
  have hb : (x:ℝ) ≤ 2^H := by exact_mod_cast hx.le
  have hc : (2:ℝ)^m ≤ gain x t*2^H :=
    le_trans (by linarith only [ha,redondeo h])
      (mul_le_mul_of_nonneg_left hb (gain_pos x t).le)
  rw [gain,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hc
  have hd : 2^m*2^t ≤ 3^oddCount x t*2^H := by exact_mod_cast hc
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [mul_comm 200,pow_add 2 (317*_),pow_mul,pow_add,mul_comm 200 H,pow_mul]
  refine (Nat.pow_le_pow_left hd 200).trans ?_
  rw [mul_pow,pow_right_comm 3,pow_mul 2 H]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide +kernel) _)

theorem hasta (hx : x < 2^H) (hz : 5001 ≤ advance x t) (h : Recordar x t) :
    t ≤ 14900*H := by
  have ha := reloj hx (m:=0) hz h
  have hl := h 0 (Nat.zero_le _)
  rw [oddCount] at hl
  omega

theorem precio {S : Finset ℕ} (h : ∀ y ∈ S, 2^m ≤ y ∧ Sigue y) :
    harm S ≤ tasa^m / (1-tasa) := by
  obtain ⟨_,_,_,hr,hr',hc,_⟩ := parametros
  let u := S.sup (Nat.log 2) + 1
  have hg (y : ℕ) (hy : y ∈ S) : Nat.log 2 y ∈ Ico m u :=
    mem_Ico.mpr ⟨Nat.le_log_of_pow_le (by decide) (h y hy).1, Nat.lt_succ_of_le (le_sup hy)⟩
  rw [harm_groups _ hg]
  refine le_trans ?_ (geometric_cost (by decide : 0<149) (by norm_num : (1:ℝ)≤94/55)
    hr hr' hc m u)
  refine sum_le_sum fun n _ => one_rank ?_
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  exact ⟨lt_of_lt_of_le (by positivity) (h y hy).1,he,he ▸ (h y hy).2⟩

end
#print axioms parametros
#print axioms recta
#print axioms suave
#print axioms redondeo
#print axioms proyeccion
#print axioms reloj
#print axioms hasta
#print axioms precio
end Ritmo
