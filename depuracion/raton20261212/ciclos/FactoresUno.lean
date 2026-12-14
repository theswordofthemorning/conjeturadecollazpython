/- Una ventana con al menos un par ahorra un factor dependiente de h.
   Con una sexta parte de pares el ahorro es absoluto. -/
import TramoUno
namespace Camaleonas
open Salidas TresUnos Real

noncomputable def ahorroPar (h : ℕ) : ℝ := 1+1/(2*h)

variable {h p q : ℕ}

theorem ahorro_banda (hh : 0<h) : 1≤ahorroPar h ∧ ahorroPar h≤3/2 := by
  unfold ahorroPar
  have he : (1:ℝ)≤h := by exact_mod_cast hh
  have ht : (1:ℝ)/(2*h)≤1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  linarith

theorem ahorro_ancho (hh : 0<h) (hp : 6*p≤5*h) :
    (13/12:ℝ)*factorUno h p≤alfaGiro := by
  have ht : (p:ℝ)/h≤5/6 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<h)]
    linarith [show 6*(p:ℝ)≤5*h by exact_mod_cast hp]
  have ha := banda_alfa
  unfold factorUno
  rcases le_total 1 (alfaGiro-1+(p:ℝ)/h) with hm|hm
  · rw [max_eq_right hm]
    linarith
  rw [max_eq_left hm]
  linarith

theorem ahorro_incompleto (hh : 0<h) (hp : p<h) :
    ahorroPar h * factorUno h p ≤ alfaGiro := by
  obtain ⟨ha,hb⟩ := banda_alfa
  have hm := ahorro_banda hh
  have hs : 0≤ahorroPar h := by linarith
  unfold factorUno
  rw [mul_max_of_nonneg _ _ hs]
  refine max_le (by linarith) ?_
  have hw : alfaGiro-1+(p:ℝ)/h≤alfaGiro-1/(h:ℝ) := by
    have hq : (p:ℝ)/h+1/(h:ℝ)≤1 := by
      rw [←add_div,div_le_one (by positivity : (0:ℝ)<h)]
      exact_mod_cast hp
    linarith
  apply le_trans (mul_le_mul_of_nonneg_left hw hs)
  have hd := mul_le_mul_of_nonneg_left hb (show (0:ℝ)≤1/(2*h) by positivity)
  have hu : (1:ℝ)/(2*h)*2=1/(h:ℝ) := by ring
  have ht := mul_le_mul_of_nonneg_right hm.1 (show (0:ℝ)≤1/(h:ℝ) by positivity)
  unfold ahorroPar at *
  linarith

theorem ahorro_pareja (hh : 0<h) (hp : p≤h) (hq : q≤h) (hd : p≠q) :
    ahorroPar h*(factorUno h p*factorUno h q)≤alfaGiro^2 := by
  have ha : 0≤alfaGiro := by linarith [banda_alfa.1]
  rw [pow_two]
  rcases lt_or_eq_of_le hp with hl|hl
  · rw [←mul_assoc]
    exact mul_le_mul (ahorro_incompleto hh hl) (factor_uno_superior hh hq)
      (by linarith [factor_uno_inferior h q]) ha
  rw [mul_comm (factorUno h p),←mul_assoc]
  exact mul_le_mul (ahorro_incompleto hh (by omega : q<h)) (factor_uno_superior hh hp)
    (by linarith [factor_uno_inferior h p]) ha

theorem peso_desde_minimo {x : ℕ} (hx : 0<x) (hm : iterar h x≤x) :
    3*peso h x ≤ 2*h := by
  have he := log_recorrido hx h
  have hy := log_le_log (by exact_mod_cast PasoGiro.iterado_positivo hx h : 0<(iterar h x:ℝ))
    (by exact_mod_cast hm : (iterar h x:ℝ)≤x)
  have hr := Finset.sum_nonneg (s:=Finset.range h) fun i _ =>
    (signo_error (PasoGiro.iterado_positivo hx i)).1
  have ht := (le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp banda_alfa.1
  have hu := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) (peso h x))
  unfold brechaCiclo at he
  have hw : 3*(peso h x:ℝ)≤2*h := by
    apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ)<2))
    linarith
  exact_mod_cast hw

#print axioms ahorro_ancho
#print axioms ahorro_pareja
#print axioms peso_desde_minimo
end Camaleonas
