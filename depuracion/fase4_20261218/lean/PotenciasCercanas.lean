import PendienteCercana

namespace PrecioVisitante
open Winding Winding.Shift Winding.History Winding.History.OpenPath
open Winding.History.OpenPath.FiniteWindow Winding.SlopeProducts.Deadline
open Winding.SlopeOrigin Real Finset
noncomputable section

variable {x y l j : ℕ}

theorem real {h w p : ℕ} (hh : 0 < h)
    (hd : 483615324366283*h < 766512153894657*(w-p)) :
    2^h * 3^p < (3:ℕ)^w := by
  have h3 : 0 < log 3 := lt_trans (by norm_num) log_intervals.2.2.1
  have hd' : (483615324366283:ℝ)*h <
      766512153894657*((w:ℝ)-p) := by
    have hwp : p ≤ w := by omega
    have he : (483615324366283:ℝ)*h <
        766512153894657*((w-p : ℕ):ℝ) := by exact_mod_cast hd
    rwa [Nat.cast_sub hwp] at he
  have h₁ := mul_lt_mul_of_pos_right menor_que_log
    (by exact_mod_cast hh : 0 < (h:ℝ))
  have h₂ := mul_lt_mul_of_pos_right hd' h3
  have hlog : log ((2:ℝ)^h*3^p) < log ((3:ℝ)^w) := by
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    linarith only [h₁,h₂]
  have hreal := (log_lt_log_iff (by positivity) (by positivity)).mp hlog
  exact_mod_cast hreal

/-- Producto estrictamente mayor que 1 en la comparación de pesos.
No se exige que los caminos sean simples ni que sea la primera cita. -/
theorem cita (hs : SmallDescent 48) (ha : ByTime 2048)
    (hm : Minimo x) (h : l < j) (hy : 0 < y)
    (he : shortcut^[l] y = shortcut^[j] x) (hp : oddCount y l ≤ 519686666000000)
    (ht : j-l < 600251839738223) :
    2^(j-l) * 3^oddCount y l < (3:ℕ)^oddCount x j :=
  real (by omega) ((comparacion hs ha hm h hy he hp).2 ht)

/-- La versión con las entradas públicas del trabajo de ciclos. Basta
la componente A de los siete lotes. -/
theorem encuentro (hs : SmallDescent 64) (ha : Collatz.ReturnChecks)
    (hm : Minimo x) (h : l < j) (hy : 0 < y)
    (he : shortcut^[l] y = shortcut^[j] x) (hp : oddCount y l ≤ 519686666000000)
    (ht : j-l < 600251839738223) :
    2^(j-l) * 3^oddCount y l < (3:ℕ)^oddCount x j :=
  cita (Winding.Slope.Bounded.Eight.of_descent hs).1 ha.A hm h hy he hp ht

end
end PrecioVisitante

#print axioms PrecioVisitante.real
#print axioms PrecioVisitante.cita
#print axioms PrecioVisitante.encuentro
