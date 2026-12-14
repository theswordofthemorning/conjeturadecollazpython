/- Con x+1 el paso impar es exacto. Para x positivo el paso par
   pierde al menos un bit respecto de un paso impar. -/
import OchentaOcho
namespace Camaleonas
open Salidas TresUnos Real Finset

noncomputable def alfaGiro : ℝ := log 3 / log 2
noncomputable def alturaUno (h x : ℕ) : ℝ :=
  1+h+(∑ i ∈ range h, bitsDe (iterar i x+1))/h

variable {x h n b : ℕ}

theorem banda_alfa : 3/2 ≤ alfaGiro ∧ alfaGiro ≤ 2 := by
  obtain ⟨hi,hs,hu,hv⟩ := bandas_log
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  unfold alfaGiro
  rw [le_div_iff₀ h2,div_le_iff₀ h2]
  constructor <;> linarith

theorem bandas_uno (hx : 0<x) (h : ℕ) :
    alturaMovil h x ≤ alturaUno h x ∧ alturaUno h x ≤ alturaMovil h x+1 := by
  have hb (i : ℕ) : bitsDe (iterar i x)≤bitsDe (iterar i x+1) ∧
      bitsDe (iterar i x+1)≤bitsDe (iterar i x)+1 := by
    have hp := PasoGiro.iterado_positivo hx i
    have h2 := log_pos (by norm_num : (1:ℝ)<2)
    have ha : 0<(iterar i x:ℝ) := by exact_mod_cast hp
    have hu := log_le_log ha (show (iterar i x:ℝ)≤↑(iterar i x+1) by push_cast; linarith)
    have hv := log_le_log (show (0:ℝ)<↑(iterar i x+1) by positivity)
      (show (↑(iterar i x+1):ℝ)≤ iterar i x*2 by exact_mod_cast (show iterar i x+1≤ iterar i x*2 by omega))
    rw [log_mul ha.ne' (by norm_num)] at hv
    unfold bitsDe
    refine ⟨div_le_div_of_nonneg_right hu h2.le,?_⟩
    rw [div_le_iff₀ h2,add_mul,div_mul_cancel₀ _ h2.ne']
    linarith
  have hl := sum_le_sum (s:=range h) fun i _ => (hb i).1
  have ht := sum_le_sum (s:=range h) fun i _ => (hb i).2
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at ht
  unfold alturaUno alturaMovil
  refine ⟨add_le_add le_rfl (div_le_div_of_nonneg_right hl (by positivity)),?_⟩
  by_cases hh : h=0
  · simp [hh]
  have hu := div_le_div_of_nonneg_right ht (Nat.cast_nonneg h)
  rw [add_div,div_self (by positivity : (h:ℝ)≠0)] at hu
  linarith

theorem altura_uno_pos (hh : 0<h) (hx : 0<x) : 0≤alturaUno h x :=
  (altura_positiva hh hx).trans (bandas_uno hx h).1

theorem paso_uno (hx : 0<x) :
    bitsDe (T x+1)-bitsDe (x+1) ≤ alfaGiro-2+(x%2:ℕ) := by
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have he (p : ℕ) (ht : (T x+1)*2^p ≤ 3*(x+1)) :
      bitsDe (T x+1)-bitsDe (x+1) ≤ alfaGiro-p := by
    have hw := log_le_log (show (0:ℝ)<↑(T x+1)*2^p by positivity)
      (show (↑(T x+1):ℝ)*2^p≤3*↑(x+1) by exact_mod_cast ht)
    rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_pow] at hw
    unfold bitsDe alfaGiro
    rw [←sub_div,div_le_iff₀ h2,sub_mul,div_mul_cancel₀ _ h2.ne']
    linarith
  rcases (show x%2=0 ∨ x%2=1 by omega) with hf|hf
  · simpa [hf] using he 2 (by unfold T; rw [if_pos hf]; norm_num; omega)
  have hp := he 1 (by unfold T; rw [if_neg (by omega)]; norm_num; omega)
  rw [hf]
  push_cast at *
  linarith

theorem suma_uno (hx : 0<x) (h : ℕ) :
    bitsDe (iterar h x+1)-bitsDe (x+1) ≤ h*(alfaGiro-2)+peso h x := by
  induction h generalizing x with
  | zero => simp [iterar,peso]
  | succ h ih =>
    have hu := ih (PasoGiro.iterado_positivo hx 1)
    rw [show iterar 1 x=T x by rfl] at hu
    have ht := paso_uno hx
    rw [iterar,peso]
    push_cast at *
    linarith

theorem cambio_uno (hh : 0<h) (hx : 0<x) :
    alturaUno h (T x)-alturaUno h x≤alfaGiro-2+(peso h x:ℝ)/h := by
  have he := sum_range_succ' (fun i => bitsDe (iterar i x+1)) h
  rw [sum_range_succ] at he
  simp only [iterar] at he
  unfold alturaUno
  rw [add_sub_add_left_eq_sub,←sub_div,div_le_iff₀ (by positivity : (0:ℝ)<h),add_mul,
      div_mul_cancel₀ _ (by positivity)]
  linarith [suma_uno hx h]

#print axioms banda_alfa
#print axioms bandas_uno
#print axioms paso_uno
#print axioms cambio_uno
end Camaleonas
