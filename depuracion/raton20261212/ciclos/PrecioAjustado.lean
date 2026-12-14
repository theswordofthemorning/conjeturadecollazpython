/- La duración ya utilizada no puede contarse a la vez como altura
   disponible tras una caída. Se toman los dos extremos de una función afín. -/
import PendienteAjustada
namespace Camaleonas
open Salidas TresUnos Real

def numeradorAjustado (P h k : ℕ) := 317*max 1 (topeCierre P h k)

def precioAjustado (P h : ℕ) : ℕ → ℕ
  | 0 => 1000
  | k+1 =>
    let e := escalaPeso h
    let v := precioAjustado P h k
    max v (1000+(numeradorAjustado P h (k+1)*v+(e-1))/e)

variable {P h k p x n r : ℕ}

theorem ajustado_mono (P h : ℕ) : Monotone (precioAjustado P h) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [precioAjustado]
  exact le_max_left _ _

theorem redondeo_ajustado (hh : 0<h) (P k : ℕ) :
    1000*escalaPeso h+numeradorAjustado P h (k+1)*precioAjustado P h k ≤
    precioAjustado P h (k+1)*escalaPeso h := by
  let e := escalaPeso h
  let a := numeradorAjustado P h (k+1)*precioAjustado P h k
  have hb : 0<e := escala_pos hh
  have he := Nat.mod_add_div (a+(e-1)) e
  have hl := Nat.mod_lt (a+(e-1)) hb
  rw [mul_comm e] at he
  rw [precioAjustado]
  apply le_trans _ (Nat.mul_le_mul_right _ (le_max_right _ _))
  rw [add_mul]
  exact Nat.add_le_add_left (show a≤(a+(e-1))/e*e by omega) _

theorem ajuste_real (hh : 0<h) (hw : p≤topeCierre P h (k+1)) :
    1000+(precioAjustado P h k:ℝ)*razonAjustada h (max 1 p)≤precioAjustado P h (k+1) := by
  have he : (0:ℝ)<escalaPeso h := by exact_mod_cast escala_pos hh
  have hf : 1000*(escalaPeso h:ℝ)+(numeradorAjustado P h (k+1):ℝ)*precioAjustado P h k ≤
      (precioAjustado P h (k+1):ℝ)*escalaPeso h := by exact_mod_cast redondeo_ajustado hh P k
  have hv : razonAjustada h (max 1 p)*escalaPeso h≤(numeradorAjustado P h (k+1):ℝ) := by
    unfold razonAjustada escalaPeso numeradorAjustado
    push_cast
    rw [div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast Nat.mul_le_mul_left 317 (max_le_max le_rfl hw)
  have hu := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) (precioAjustado P h k))
  apply le_of_mul_le_mul_right _ he
  linarith only [hu,hf]

theorem sumar_ajuste {A B L w U V a : ℝ} (hu : 0≤U) (huv : U≤V)
    (hl : 0≤L) (hd : L≤A) (hb : B≤A+L*(a-1)) (hw : 1000*w≤U*B)
    (hv : 1000+U*a≤V) : 1000*(L+w)≤V*A := by
  linarith only [hw,mul_le_mul_of_nonneg_left hb hu,
    mul_le_mul_of_nonneg_right huv (sub_nonneg.mpr hd),mul_le_mul_of_nonneg_right hv hl]

#print axioms ajuste_real
#print axioms sumar_ajuste
end Camaleonas
