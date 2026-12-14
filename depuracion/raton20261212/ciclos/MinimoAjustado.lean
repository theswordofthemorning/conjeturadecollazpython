/- Sumar las distancias al extremo, en lugar de usar d en toda la ventana. -/
import CienGiro
namespace Camaleonas
open Salidas TresUnos Real Finset
variable {n x y : ℕ}

theorem error_76 (hx : 2^76≤x) :
    3*2^76*errorImpar x ≤ (if x<2^130 then (1:ℝ) else 0)+1/2^54 := by
  have hp : 0<x := by omega
  have hu := mul_le_mul_of_nonneg_left (signo_error hp).2 (show (0:ℝ)≤3*2^76 by positivity)
  apply le_trans hu
  rw [mul_one_div,div_le_iff₀ (by positivity : (0:ℝ)<3*x)]
  split
  · have ht : (2:ℝ)^76≤x := by exact_mod_cast hx
    linarith
  · rename_i h
    have ht : (2:ℝ)^130≤x := by exact_mod_cast Nat.le_of_not_gt h
    linarith

theorem techo_76 (hr : Rotacion n x y) (hs : desacuerdos n x y≤100)
    (hm : ∀ i, x≤ iterar i x) (hl : n<topeOchenta) : x<2^76 := by
  by_contra! hx
  have ho := minimo_impar (by omega : 0<x) hm
  have hv := vuelta_log (by omega) hr.longitud hr.vuelta ho
  have hb := (bandas_vuelta n _ hv.2).2.1 hl
  have he : 3*2^76*brechaCiclo n (peso n x) ≤ 21000+(n:ℝ)*(1/2^54) := by
    rw [hv.1,mul_sum]
    have hp := sum_le_sum (s:=range n) (fun i _ => error_76 (hx.trans (hm i)))
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_boole] at hp
    have hc := cantidad_bajas hr (cien_razon hs) 130 0
    rw [plazoD,Nat.mul_one] at hc
    have ht : (fasesBajas n x 130).card≤21000 := by omega
    exact hp.trans (add_le_add_left (by exact_mod_cast ht) _)
  have ht : (n:ℝ)<7354673373747273033 := by exact_mod_cast hl
  linarith

variable {h b : ℕ}

theorem doble_suma (h : ℕ) : 2*(∑ i ∈ range h, (i:ℝ))+h=(h:ℝ)*h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ]
    push_cast
    linarith

theorem altura_ajustada (hh : 0<h) (hx : 0<x) (hb : iterar h x<2^b) :
    alturaMovil h x≤b+(h:ℝ)+1+((h:ℝ)+1)/2 := by
  have h2 : 0<log 2 := log_pos (by norm_num)
  have ht : bitsDe (iterar h x)<b := by
    rw [bitsDe,div_lt_iff₀ h2,←log_pow]
    exact log_lt_log (by exact_mod_cast PasoGiro.iterado_positivo hx h) (by exact_mod_cast hb)
  have hi (i : ℕ) (hi : i ∈ range h) : bitsDe (iterar i x) ≤ b+(h:ℝ)-i := by
    have hj := mem_range.mp hi
    have hu := (bits_cerca (PasoGiro.iterado_positivo hx i) (h-i)).2
    rw [←sumar,Nat.add_sub_of_le hj.le,Nat.cast_sub hj.le] at hu
    linarith
  have he := sum_le_sum hi
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at he
  have ht' : (∑ i ∈ range h, bitsDe (iterar i x))/h ≤ b+((h:ℝ)+1)/2 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<h)]
    linarith only [he,doble_suma h]
  unfold alturaMovil
  linarith

#print axioms techo_76
#print axioms altura_ajustada
end Camaleonas
