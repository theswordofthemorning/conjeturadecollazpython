/- Acumulación por familias. Al dividir por el producto restante
   basta una constante absoluta incluso para la tasa de −17. -/
import TasasCopia
namespace Camaleonas
open Salidas TresUnos CambiosFantasma Real

theorem producto_minimo (cs : List Tramo) : 1≤productoCopia cs := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    rw [productoCopia]
    exact one_le_mul_of_one_le_of_one_le (by linarith [tasa_minima c.g]) ih

theorem sumar_tasa {A B L r V W : ℝ} (ha : 0≤A) (hv : 1≤V) (hr : 1+1/120≤r)
    (hl : L≤A) (hb : B≤r*A+5) (hw : W≤120*(V-1)*(B+600)) :
    L+W≤120*(r*V-1)*(A+600) := by
  have hi : B+600≤r*(A+600) := by linarith
  have he := mul_le_mul_of_nonneg_left hi (show 0≤120*(V-1) by linarith)
  have ht := mul_le_mul_of_nonneg_right hr (show 0≤A+600 by linarith)
  linarith only [ht,he,hw,hl]

theorem duracion_por_familia {x : ℕ} {cs : List Tramo} (hx : 0<x)
    (hv : Valida cs) (hi : Imitacion x cs) :
    (pasos cs:ℝ)≤120*(productoCopia cs-1)*(bitsCopia x+600) := by
  induction cs generalizing x with
  | nil => simp [pasos,productoCopia]
  | cons c cs ih =>
    obtain ⟨hs,ht⟩ := hi
    have hg := (hv c (by simp)).2
    have ha := ih (CambiosFantasma.positivo hx c.l)
      (fun d hd => hv d (by simp [hd])) ht
    rw [pasos,productoCopia,Nat.cast_add]
    exact sumar_tasa (copia_no_neg x) (producto_minimo cs) (tasa_minima _)
      (plazo_copia hx hg hs) (altura_tasa hx hg hs) ha

#check duracion_por_familia
#print axioms producto_minimo
#print axioms duracion_por_familia
end Camaleonas
