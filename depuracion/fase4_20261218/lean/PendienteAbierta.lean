import BandaDeRelojes

namespace CotaAbierta
open Winding Winding.Shift Winding.History Winding.History.OpenPath
open Winding.History.OpenPath.FiniteWindow Winding.SlopeProducts.Deadline
open Winding.SlopeOrigin Winding.Slope.Bounded Winding.Slope.Bounded.Eight
open Real Finset
noncomputable section

variable {x y i j n c m s t l : ℕ} {K : ℤ}

theorem superior : 4300088629776831 * log 3 < 6815479227973696 * log 2 := by
  linarith only [log_intervals.1,log_intervals.2.2.2]

theorem signo {h d : ℤ} (he : 4300088629776831*h ≤ 6815479227973696*d)
    (ha : h < 600251839738223) (hn : h ≠ 0) :
    (h:ℝ)*log 2 < (d:ℝ)*log 3 := by
  have hp : 0 < log 3 := lt_trans (by norm_num) log_intervals.2.2.1
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · have ha' : (4300088629776831:ℝ)*h ≤ 6815479227973696*d := by exact_mod_cast he
    have h₁ := mul_lt_mul_of_neg_right superior (by exact_mod_cast hneg : (h:ℝ) < 0)
    have h₂ := mul_le_mul_of_nonneg_right ha' hp.le
    linarith only [h₁,h₂]
  · have H : 483615324366283*h < 766512153894657*d := by
      by_contra! hu
      let u := 483615324366283*h - 766512153894657*d
      have hu' : 0 ≤ u := sub_nonneg.mpr hu
      have h₀ : h = 6815479227973696*u - 766512153894657 *
          (4300088629776831*h - 6815479227973696*d) := by unfold u; ring
      have h₁ : u < 1 := by linarith only [h₀,he,ha]
      have h₂ : u = 0 := le_antisymm (Int.le_of_lt_add_one h₁) hu'
      have h₃ : 4300088629776831*h < 6815479227973696*d := by
        linarith only [h₀,h₂,hpos]
      have h₄ := Int.add_one_le_of_lt h₃
      linarith only [h₀,h₂,h₄,ha]
    have ha' : (483615324366283:ℝ)*h < 766512153894657*d := by exact_mod_cast H
    have h₁ := mul_lt_mul_of_pos_right PrecioVisitante.menor_que_log
      (by exact_mod_cast hpos : 0 < (h:ℝ))
    have h₂ := mul_lt_mul_of_pos_right ha' hp
    linarith only [h₁,h₂]

theorem potencias {w v : ℕ}
    (he : (4300088629776831:ℤ)*((j:ℤ)-l) ≤ 6815479227973696*((w:ℤ)-v))
    (ha : j-l < 600251839738223) (hn : j ≠ l) :
    2^j * 3^v < 2^l * (3:ℕ)^w := by
  have u := signo he (by omega) (by omega)
  push_cast at u
  have hlog : log ((2:ℝ)^j*3^v) < log ((2:ℝ)^l*3^w) := by
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow,log_pow]
    linarith only [u]
  have hreal := (log_lt_log_iff (by positivity) (by positivity)).mp hlog
  exact_mod_cast hreal

theorem cruce (hs : SmallDescent 64) (ha : Collatz.ReturnChecks)
    (hm : PrecioVisitante.Minimo x) (hy : 0 < y)
    (he : shortcut^[l] y = shortcut^[j] x) (hw : oddCount y l ≤ 10470000000000000)
    (hp : j-l < 600251839738223) (hn : l-j < 83130157078217) (h : j ≠ l) :
    2^j * 3^oddCount y l < 2^l * (3:ℕ)^oddCount x j := by
  have h₀ := (proyeccion (veinticinco hs ha hm hy he hw)).1 (by omega) (by omega)
  exact potencias h₀ hp h

end
end CotaAbierta

#print axioms CotaAbierta.superior
#print axioms CotaAbierta.signo
#print axioms CotaAbierta.potencias
#print axioms CotaAbierta.cruce
