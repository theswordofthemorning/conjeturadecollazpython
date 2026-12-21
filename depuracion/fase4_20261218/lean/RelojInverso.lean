import PotenciasCercanas

namespace PrecioVisitante
open Winding Winding.Shift Winding.History Winding.History.OpenPath
open Winding.History.OpenPath.FiniteWindow Winding.SlopeProducts.Deadline
open Winding.SlopeOrigin Real Finset
noncomputable section

variable {x y l j : ℕ}

theorem mayor_que_log : 431166034846567 * log 3 < 683381996816440 * log 2 := by
  have h := eta_pos
  unfold eta ell at h
  norm_num [P,Q] at h
  linarith only [h]

theorem negativo {h d : ℤ} (hh : -83130157078217 < h) (hn : h ≤ 0)
    (he : 431166034846567*h - 683381996816440*d ≤ 1) :
    431166034846567*h ≤ 683381996816440*d := by
  by_contra! hp
  have hr : 431166034846567*h - 683381996816440*d = 1 :=
    le_antisymm he (Int.add_one_le_of_lt (sub_pos.mpr hp))
  let t := 600251839738223*d - 378716745326851*h
  have eh : h = 600251839738223 + 683381996816440*t := by
    unfold t
    linarith only [hr]
  have ht : 0 ≤ t := by
    by_contra! hneg
    have hs : t ≤ -1 := Int.le_sub_one_of_lt hneg
    linarith only [eh,hs,hh]
  linarith only [eh,ht,hn]

theorem inverso {h w v : ℕ} (hh : 0 < h)
    (hd : (683381996816440:ℤ)*((v:ℤ)-w) ≤ 431166034846567*(h:ℤ)) :
    3^v < 2^h * (3:ℕ)^w := by
  have h3 : 0 < log 3 := lt_trans (by norm_num) log_intervals.2.2.1
  have hd' : (683381996816440:ℝ)*((v:ℝ)-w) ≤ 431166034846567*(h:ℝ) := by
    exact_mod_cast hd
  have h₁ := mul_lt_mul_of_pos_right mayor_que_log
    (by exact_mod_cast hh : 0 < (h:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right hd' h3.le
  have hlog : log ((3:ℝ)^v) < log ((2:ℝ)^h*3^w) := by
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    linarith only [h₁,h₂]
  have hreal := (log_lt_log_iff (by positivity) (by positivity)).mp hlog
  exact_mod_cast hreal

theorem tarde (hs : SmallDescent 48) (ha : ByTime 2048)
    (hm : Minimo x) (h : j < l) (hy : 0 < y)
    (he : shortcut^[l] y = shortcut^[j] x) (hp : oddCount y l ≤ 519686666000000)
    (ht : l-j < 83130157078217) :
    3^oddCount y l < 2^(l-j) * (3:ℕ)^oddCount x j := by
  obtain ⟨ho,hf⟩ := piso hs hm
  have a := tope hs ha ho hf he (hm.2 j l y hy he) hp
  have b := negativo (by omega) (by omega) a
  apply inverso (by omega)
  omega

theorem iguales (hs : SmallDescent 48) (ha : ByTime 2048)
    (hm : Minimo x) (hy : 0 < y) (he : shortcut^[j] y = shortcut^[j] x)
    (hp : oddCount y j ≤ 519686666000000) :
    oddCount y j ≤ oddCount x j := by
  obtain ⟨ho,hf⟩ := piso hs hm
  have a := tope hs ha ho hf he (hm.2 j j y hy he) hp
  omega

end
end PrecioVisitante

#print axioms PrecioVisitante.mayor_que_log
#print axioms PrecioVisitante.negativo
#print axioms PrecioVisitante.inverso
#print axioms PrecioVisitante.tarde
#print axioms PrecioVisitante.iguales
