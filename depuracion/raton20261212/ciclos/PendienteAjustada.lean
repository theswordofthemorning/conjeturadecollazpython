/- Mantener la pérdida de altura cuando la pendiente es negativa.
   Se permite peso uno en vez de cero para cubrir el error logarítmico. -/
import CienGiro
namespace Camaleonas
open Salidas TresUnos Real Finset
variable {h x n p : ℕ}

noncomputable def razonAjustada (h p : ℕ) : ℝ := 317*p/(200*h)

theorem pendiente_ajustada (hh : 0<h) (ht : h≤5264) (hp : PisoVentana x) :
    alturaMovil h (T x)-alturaMovil h x ≤ razonAjustada h (max 1 (peso h x))-1 := by
  have h0 := hp.positivo
  have hx := log_recorrido h0 h
  unfold brechaCiclo at hx
  have h2 : 0<log 2 := log_pos (by norm_num)
  have hh' : (0:ℝ)<h := by positivity
  have herr : ∑ i ∈ range h, errorImpar (iterar i x) ≤ 1/10^10 := by
    apply le_trans (b:=∑ _i ∈ range h, (1:ℝ)/(3*2^71))
    · apply sum_le_sum
      intro i _
      have hi : (2:ℝ)^71≤ iterar i x := by exact_mod_cast hp i
      exact (signo_error (PasoGiro.iterado_positivo h0 i)).2.trans
        (one_div_le_one_div_of_le (by positivity) (by linarith))
    rw [sum_const,card_range,nsmul_eq_mul]
    have : (h:ℝ)≤5264 := by exact_mod_cast ht
    linarith
  rw [cambio_altura,bitsDe,bitsDe,←sub_div,div_le_iff₀ hh',div_le_iff₀ h2]
  obtain ⟨hl,_,_,hu⟩ := bandas_log
  have h3 := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (max 1 (peso h x)))
  have h4 := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (max 1 (peso h x)))
  have hw : 317*((max 1 (peso h x):ℕ):ℝ)=razonAjustada h (max 1 (peso h x))*(200*h) :=
    (div_mul_cancel₀ _ (by positivity : (200:ℝ)*h≠0)).symm
  have he := congrArg (· * log 2) hw
  have hpos : 0<log 3 := log_pos (by norm_num)
  have h5 := mul_le_mul_of_nonneg_right (show (peso h x:ℝ)≤((max 1 (peso h x):ℕ):ℝ) by
    exact_mod_cast le_max_right 1 (peso h x)) hpos.le
  linarith [show (1:ℝ)≤((max 1 (peso h x):ℕ):ℝ) by exact_mod_cast le_max_left 1 (peso h x)]

theorem tramo_ajustado (hh : 0<h) (ht : h≤5264) (hp : PisoVentana x)
    (hd : desacuerdos n x (iterar h x)=0) :
    alturaMovil h (iterar (n+1) x) ≤ alturaMovil h x+
      ((n:ℝ)+1)*(razonAjustada h (max 1 (peso h x))-1) := by
  induction n with
  | zero =>
    simp only [iterar,Nat.cast_zero,zero_add,one_mul]
    linarith [pendiente_ajustada hh ht hp]
  | succ n ih =>
    have he := peso_trasladado h (n+1) x
    have hy : peso h (iterar (n+1) x)=peso h x := by unfold desacuerdos at hd; omega
    rw [desacuerdos_suma] at hd
    have hu := pendiente_ajustada hh ht (hp.avanzar (n+1))
    rw [hy] at hu
    rw [sumar (n+1) 1,show iterar 1 (iterar (n+1) x)=T (iterar (n+1) x) by rfl]
    push_cast
    linarith [ih (by omega)]

#print axioms tramo_ajustado
end Camaleonas
