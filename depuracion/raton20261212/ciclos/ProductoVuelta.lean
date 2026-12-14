/- El error aditivo del atajo, primero uniforme y luego ponderado
   por el número de lugares bajos. -/
import SepararVueltas
import CargosBajos
namespace Camaleonas
open Salidas TresUnos Real Finset

noncomputable def errorImpar (x : ℕ) : ℝ :=
  if x%2=0 then 0 else log (1+1/(3*x))

theorem signo_error {x : ℕ} (hx : 0<x) : 0≤errorImpar x ∧ errorImpar x≤1/(3*x:ℝ) := by
  unfold errorImpar
  split
  · exact ⟨le_rfl,by positivity⟩
  exact ⟨log_nonneg (by simp),by
    have := log_le_sub_one_of_pos (show (0:ℝ)<1+1/(3*x) by positivity)
    linarith⟩

theorem log_paso {x : ℕ} (hx : 0<x) :
    log (T x) + log 2 = log x + (↑(x%2:ℕ):ℝ)*log 3 + errorImpar x := by
  have hp : 0<T x := PasoGiro.iterado_positivo hx 1
  rw [←Real.log_mul (by positivity) (by norm_num)]
  by_cases he : x%2=0
  · have h : (T x:ℝ)*2=x := by exact_mod_cast (show T x*2=x by unfold T; split <;> omega)
    rw [h,errorImpar,if_pos he,he]
    simp
  have ho : x%2=1 := by omega
  have h : (T x:ℝ)*2=3*x+1 := by exact_mod_cast (show T x*2=3*x+1 by unfold T; split <;> omega)
  rw [h,errorImpar,if_neg he,ho,Nat.cast_one,one_mul,←Real.log_mul (by positivity) (by norm_num),
      ←Real.log_mul (by positivity) (by positivity)]
  congr 1
  field_simp

theorem log_recorrido {x : ℕ} (hx : 0<x) (n : ℕ) :
    log (iterar n x) + brechaCiclo n (peso n x) =
    log x + ∑ i ∈ range n, errorImpar (iterar i x) := by
  induction n generalizing x with
  | zero => simp [iterar,brechaCiclo,peso]
  | succ n ih =>
    have ht := ih (x:=T x) (PasoGiro.iterado_positivo hx 1)
    rw [sum_range_succ',iterar,peso]
    simp only [iterar]
    unfold brechaCiclo at ht ⊢
    push_cast
    linarith [log_paso hx]

theorem vuelta_log {n x : ℕ} (hx : 0<x) (hn : 0<n) (hv : iterar n x=x)
    (ho : x%2=1) :
    brechaCiclo n (peso n x)=∑ i ∈ range n, errorImpar (iterar i x) ∧
    0<brechaCiclo n (peso n x) := by
  have h := log_recorrido hx n
  rw [hv,add_right_inj] at h
  refine ⟨h,?_⟩
  rw [h]
  apply sum_pos'
  · intro i _
    exact (signo_error (PasoGiro.iterado_positivo hx i)).1
  refine ⟨0,mem_range.mpr hn,?_⟩
  simp only [iterar,errorImpar,ho,one_ne_zero,↓reduceIte]
  exact log_pos (by simp; positivity)

theorem cota_minimo {n x : ℕ} (hx : 0<x) (hn : 0<n) (hv : iterar n x=x)
    (ho : x%2=1) (hm : ∀ i, x≤ iterar i x) :
    3*x*brechaCiclo n (peso n x) ≤ n := by
  rw [(vuelta_log hx hn hv ho).1,mul_sum]
  apply le_trans (b:=∑ _i ∈ range n, (1:ℝ))
  · apply sum_le_sum
    intro i _
    have hp := PasoGiro.iterado_positivo hx i
    have he := (signo_error hp).2
    have hq : 3*(x:ℝ) ≤ 3*iterar i x := by exact_mod_cast Nat.mul_le_mul_left 3 (hm i)
    have hh := mul_le_mul hq he (signo_error hp).1 (by positivity)
    apply le_trans hh
    rw [mul_one_div,div_self (by positivity)]
  · simp

theorem cota_ponderada {x : ℕ} (hx : 2^71≤x) :
    27*2^71*errorImpar x ≤ (cargo x:ℝ)+9/2^59 := by
  have hp : 0<x := by omega
  have he := mul_le_mul_of_nonneg_left (signo_error hp).2 (show (0:ℝ)≤27*2^71 by norm_num)
  by_cases hb : x<2^130
  · by_cases ho : x%2=0
    · rw [errorImpar,if_pos ho,mul_zero]; positivity
    have ht : (9:ℝ)*2^71 ≤ (cargo x:ℝ)*x := by exact_mod_cast paga hx (by omega) hb
    apply le_trans he
    rw [mul_one_div,div_le_iff₀ (by positivity : (0:ℝ)<3*x)]
    linarith [show (0:ℝ)≤x by positivity]
  have ht : (2:ℝ)^130 ≤ x := by exact_mod_cast Nat.le_of_not_gt hb
  apply le_trans he
  rw [cargo_nulo (Nat.le_of_not_gt hb),Nat.cast_zero,zero_add,mul_one_div,
    div_le_iff₀ (by positivity : (0:ℝ)<3*x)]
  linarith

#print axioms vuelta_log
#print axioms cota_minimo
#print axioms cota_ponderada
end Camaleonas
