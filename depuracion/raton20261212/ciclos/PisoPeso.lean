/- Cota superior para el mínimo y una cota inferior del período
   cuando hay a lo sumo cien desacuerdos. -/
import TramosPeso
import Pliegue
namespace Camaleonas
open Salidas TresUnos Real Finset
variable {n x y : ℕ}

theorem error_ochenta (hx : 2^80≤x) :
    3*2^80*errorImpar x ≤ (if x<2^130 then (1:ℝ) else 0)+1/2^50 := by
  have hp : 0<x := by omega
  have hu := mul_le_mul_of_nonneg_left (signo_error hp).2 (show (0:ℝ)≤3*2^80 by positivity)
  apply le_trans hu
  rw [mul_one_div,div_le_iff₀ (by positivity : (0:ℝ)<3*x)]
  split
  · have ht : (2:ℝ)^80≤x := by exact_mod_cast hx
    linarith
  · rename_i h
    have ht : (2:ℝ)^130≤x := by exact_mod_cast Nat.le_of_not_gt h
    linarith

theorem cien_razon {s : ℕ} (hs : s≤100) : 3^(s/2)≤2^80 :=
  (Nat.pow_le_pow_right (by decide : 0<3) (show s/2≤50 by omega)).trans (by decide +kernel)

theorem techo_minimo (hr : Rotacion n x y) (hs : desacuerdos n x y≤100)
    (hm : ∀ i, x≤ iterar i x) (hl : n<2^65) : x<2^80 := by
  by_contra! hx
  have ho := minimo_impar (by omega : 0<x) hm
  have hv := vuelta_log (by omega) hr.longitud hr.vuelta ho
  have hb := (bandas_vuelta n _ hv.2).1 hl
  have he : 3*2^80*brechaCiclo n (peso n x) ≤ 21000+(n:ℝ)*(1/2^50) := by
    rw [hv.1,mul_sum]
    have hp := sum_le_sum (s:=range n) (fun i _ => error_ochenta (hx.trans (hm i)))
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_boole] at hp
    have hc := cantidad_bajas hr (cien_razon hs) 130 0
    rw [plazoD,Nat.mul_one] at hc
    have ht : (fasesBajas n x 130).card≤21000 := by omega
    exact hp.trans (add_le_add_left (by exact_mod_cast ht) _)
  have ht : (n:ℝ)<2^65 := by exact_mod_cast hl
  linarith

set_option maxRecDepth 4096 in
theorem marcas_cien (hr : Rotacion n x y) (hs : desacuerdos n x y≤100)
    (hx : x<2^80) (hn : 2^57≤n) :
    Pliegue n x y 210 100 60 (Bajo n x) := by
  refine ⟨⟨hr.longitud,hx.trans_le (by decide)⟩,fun hi => hi.1,hs,?_,?_⟩
  · intro _
    exact ⟨by decide,by decide,lt_of_lt_of_le (by decide +kernel) hn,
      lt_of_lt_of_le (by decide +kernel) hn⟩
  intro i j s hi hij hj hd
  obtain ⟨hg,he⟩ := girar_par hr i hi.1.le
  have hv : iterar i y<2^210 := razon_bits hg (cien_razon (he.le.trans hs)) hi.2
  have hu : iterar i x<2^210 := hi.2.trans_le (by decide)
  have ht := desacuerdos_suma i (j-i) x y
  rw [Nat.add_sub_of_le hij] at ht
  exact plazo_desacuerdos hu hv (by omega)
    (by rw [←sumar,←sumar,Nat.add_sub_of_le hij]; exact (girar_par hr j hj).1.distinta)

theorem minimo_periodo_cien (hr : Rotacion n x y) (hs : desacuerdos n x y≤100)
    (hx : 2^71≤x) (hm : ∀ i, x≤ iterar i x) : umbralLargo≤n := by
  apply Nat.le_of_not_gt
  intro hl
  have hn := escala_57 hr hx hm (hs.trans (by decide))
  have ht := techo_minimo hr hs hm (hl.trans (by decide))
  have hg := marcas_cien hr hs ht hn
  have ho := minimo_impar (by omega : 0<x) hm
  have hv := vuelta_log (by omega) hr.longitud hr.vuelta ho
  have hb := (bandas_vuelta n _ hv.2).2.2 hl
  have hp (i : ℕ) := hx.trans (hm i)
  let marca := fun i => marcaDe 60 100 (desacuerdos i x y)
  have hc : ∑ i ∈ range n, cargo (iterar i x) ≤ 41*(70*19) :=
    suma_por_marcas 70 marca hp (fun hi hj hij he => hg.igual hi hj hij he)
      (fun hi => hg.etiqueta hi)
  have he : 27*2^71*brechaCiclo n (peso n x) ≤ 41*(70*19)+(n:ℝ)*(9/2^59) := by
    rw [hv.1,mul_sum]
    have hu := sum_le_sum (s:=range n) (fun i _ => cota_ponderada (hp i))
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hu
    exact hu.trans (add_le_add_left (by exact_mod_cast hc) _)
  have hz : (n:ℝ)<630118245525664765 := by exact_mod_cast hl
  linarith

#print axioms techo_minimo
#print axioms marcas_cien
#print axioms minimo_periodo_cien
end Camaleonas
