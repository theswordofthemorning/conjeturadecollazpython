/- Ejemplo sin barrido de orígenes. Un millón de entradas de T,
   permitiendo seguir la órbita si ya se llegó a 1. -/
import ProductoCopia
namespace Camaleonas
open Salidas CambiosFantasma Real

variable {x : ℕ} {cs : List Tramo}

theorem alfa_copia_fina : alfaCopia≤158497/100000 := by
  obtain ⟨hi,_,_,hv⟩ := bandas_log
  unfold alfaCopia
  rw [div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
  linarith

set_option exponentiation.threshold 1100 in
set_option maxRecDepth 4096 in
theorem bits_mil (ht : x<2^1000) : bitsCopia x≤1001 := by
  have hl : x+136≤2^1001 := by omega
  have hu : (x:ℝ)+136≤2^1001 := by exact_mod_cast hl
  have he := log_le_log (by positivity) hu
  rw [log_pow] at he
  unfold bitsCopia
  rw [div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
  exact_mod_cast he

theorem potencia_chica {p q m : ℕ} (hq : 0<q) (hc : 100*p^m≤617*q^m) :
    ((p:ℝ)/q)^m≤617/100 := by
  rw [div_pow,div_le_div_iff₀ (by positivity) (by norm_num),mul_comm _ (100:ℝ)]
  exact_mod_cast hc

theorem tasa_producto {r : ℝ} (hr : 1≤r) (hc : ∀ c∈cs, tasaCopia c.g≤r) :
    productoCopia cs≤r^cs.length := by
  induction cs with
  | nil => simp [productoCopia]
  | cons c cs ih =>
    rw [productoCopia,List.length_cons,pow_succ']
    exact mul_le_mul (hc c (by simp)) (ih (fun a ha => hc a (by simp [ha])))
      (by linarith [producto_minimo cs]) (by linarith)

theorem umbral_producto (hx : 0<x) (ht : x<2^1000) (hv : Valida cs)
    (hi : Imitacion x cs) (hl : 1000000≤pasos cs) :
    (617:ℝ)/100<productoCopia cs := by
  by_contra! hp
  have hu := mul_le_mul (show 120*(productoCopia cs-1)≤120*(617/100-1) by linarith)
    (show bitsCopia x+600≤1001+600 by linarith [bits_mil ht])
    (by linarith [copia_no_neg x]) (by norm_num)
  linarith only [hu,duracion_por_familia hx hv hi,
    show (1000000:ℝ)≤pasos cs by exact_mod_cast hl]

theorem millon_copia (hx : 0<x) (ht : x<2^1000) (hv : Valida cs)
    (hi : Imitacion x cs) (hl : 1000000≤pasos cs) :
    20≤cs.length ∧ ((∀ c∈cs, c.g≠1) → 34≤cs.length) ∧
      ((∀ c∈cs, 10<c.g) → 213≤cs.length) := by
  have hp := umbral_producto hx ht hv hi hl
  refine ⟨?_,?_,?_⟩
  · by_contra! he
    have ht' : razonCopia≤25121299009/15000000000 := by
      unfold razonCopia
      have := pow_le_pow_left₀ (by linarith [banda_copia.1]) alfa_copia_fina 2
      linarith
    have hd : (25121299009/15000000000:ℝ)^9≤104 := by norm_num
    have hu := (pow_le_pow_right₀ (by linarith [razon_minima] : 1≤razonCopia)
      (show cs.length/2≤9 by omega)).trans
      ((pow_le_pow_left₀ (by linarith [razon_minima]) ht' 9).trans hd)
    have hh := mul_le_mul (show 7*razonCopia^(cs.length/2)-6≤7*104-6 by linarith)
      (show log (x+136:ℝ)/log 2+14≤1001+14 by have := bits_mil ht; unfold bitsCopia at this; linarith)
      (by have := copia_no_neg x; unfold bitsCopia at this; linarith) (by norm_num)
    linarith only [hh,longitud_cadenas hx hv hi rfl le_rfl,
      show (1000000:ℝ)≤pasos cs by exact_mod_cast hl]
  · intro hg
    by_contra! he
    have hu : ∀ c∈cs, tasaCopia c.g≤158497/150000 := by
      intro c hc
      rw [tasaCopia,if_neg (hg c hc)]
      split <;> linarith [alfa_copia_fina]
    have hd := (tasa_producto (by norm_num) hu).trans
      (pow_le_pow_right₀ (by norm_num) (show cs.length≤33 by omega))
    exact hp.not_ge (hd.trans (potencia_chica (q:=150000) (p:=158497) (by decide) (by decide +kernel)))
  intro hg
  by_contra! he
  have hu : ∀ c∈cs, tasaCopia c.g≤1109479/1100000 := by
    intro c hc
    have := hg c hc
    rw [tasaCopia,if_neg (by omega),if_neg (by omega)]
    linarith [alfa_copia_fina]
  have hd := (tasa_producto (by norm_num) hu).trans
    (pow_le_pow_right₀ (by norm_num) (show cs.length≤212 by omega))
  exact hp.not_ge (hd.trans (potencia_chica (q:=1100000) (p:=1109479) (by decide) (by decide +kernel)))

#check millon_copia
#print axioms umbral_producto
#print axioms millon_copia
end Camaleonas
