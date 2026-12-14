/- Ochenta y dos discrepancias en todo giro propio. Las hipótesis
   m≥2^71 y la estimación de Rhin son explícitas. -/
import ProductoVuelta
import SumaCargos
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Camaleonas
open Salidas TresUnos Real Finset

theorem suma_ponderada {n x y : ℕ} (hr : Rotacion n x y) (hd : desacuerdos n x y≤80)
    (hx : x<2^129) (ho : x%2=1) (hm : ∀ i, 2^71≤ iterar i x) :
    27*2^71*brechaCiclo n (peso n x) ≤ (cupo n:ℝ)*(65*19)+n*(9/2^59) := by
  rw [(vuelta_log (by omega) hr.longitud hr.vuelta ho).1,mul_sum]
  have hp := sum_le_sum (s:=range n) (fun i _ => cota_ponderada (hm i))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hp
  apply le_trans hp
  exact add_le_add_left (by exact_mod_cast suma_cargos hr hd hx hm) _

theorem dos_rangos {n q : ℕ} (hp : 0<brechaCiclo n q) (hn : n<topeOchenta) :
    (cupo n:ℝ)*(65*19)+n*(9/2^59) < 27*2^71*brechaCiclo n q := by
  obtain ⟨_,ha,hb⟩ := bandas_vuelta n q hp
  have hl : (n:ℝ)<7354673373747273033 := by exact_mod_cast hn
  by_cases ht : n<umbralLargo
  · rw [cupo,if_pos ht]
    norm_num
    linarith [hb ht]
  rw [cupo,if_neg ht]
  norm_num
  linarith [ha hn]

theorem minimo_impar {x : ℕ} (hx : 0<x) (hm : ∀ i, x≤ iterar i x) : x%2=1 := by
  have ht : x≤T x := hm 1
  unfold T at ht
  split at ht <;> omega

theorem ochenta_dos_finito {n x y : ℕ} (hr : Rotacion n x y) (hx : 2^71≤x)
    (hm : ∀ i, x≤ iterar i x) (hn : n<2^65) : 82≤desacuerdos n x y := by
  have ho := minimo_impar (by omega : 0<x) hm
  have hp := (vuelta_log (by omega) hr.longitud hr.vuelta ho).2
  have hl := (bandas_vuelta n (peso n x) hp).1 hn
  have hu := cota_minimo (by omega) hr.longitud hr.vuelta ho hm
  have ht : (n:ℝ)<2^65 := by exact_mod_cast hn
  have hs : (x:ℝ)<2^129 := by
    have hv := mul_le_mul_of_nonneg_left hl (show (0:ℝ)≤3*x by positivity)
    linarith
  have hb : x<2^129 := by exact_mod_cast hs
  by_contra! hd
  have hc : desacuerdos n x y≤80 := by have := paridad_rotacion hr; omega
  have hw := ciclo_menor_tope hr hc hb
  exact not_le_of_gt (dos_rangos hp hw) (suma_ponderada hr hc hb ho (fun i => hx.trans (hm i)))

theorem ochenta_dos_polinomio {n x y : ℕ} (hr : Rotacion n x y) (hx : 2^71≤x)
    (hm : ∀ i, x≤ iterar i x) (hl : x≤n^15) : 82≤desacuerdos n x y := by
  by_contra! hd
  have hc : desacuerdos n x y≤80 := by have := paridad_rotacion hr; omega
  exact not_le_of_gt hd (ochenta_dos_finito hr hx hm (ciclo_menor_65 hr hc hl))

/-- Misma proposición homogénea que OcelotasRhin.RhinHomogenea 2. -/
def CotaRhin : Prop :=
  ∀ u v : ℤ, (2:ℤ) ≤ max |u| |v| →
    ((max |u| |v| : ℤ):ℝ)^(-(133/10:ℝ)) ≤ |(u:ℝ)*log 2+(v:ℝ)*log 3|

theorem minimo_por_rhin (hR : CotaRhin) {n x : ℕ} (hn : 2≤n) (hx : 0<x)
    (hv : iterar n x=x) (hm : ∀ i, x≤ iterar i x) : x≤n^15 := by
  have ho := minimo_impar hx hm
  have hp := (vuelta_log hx (by omega) hv ho).2
  have hu := cota_minimo hx (by omega) hv ho hm
  have hq : |(n:ℤ)| ⊔ |-(peso n x:ℤ)|=(n:ℤ) := by
    rw [abs_neg,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    exact max_eq_left (by exact_mod_cast PasoGiro.longitud_peso n x)
  unfold brechaCiclo at hp hu
  have hh := hR (n:ℤ) (-(peso n x:ℤ)) (by rw [hq]; omega)
  rw [hq,Int.cast_natCast,Int.cast_neg,Int.cast_natCast,neg_mul,←sub_eq_add_neg,abs_of_pos hp] at hh
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (by omega : 1≤n)
  have hg := Real.rpow_le_rpow_of_exponent_le hn1
    (show -((14:ℕ):ℝ)≤-(133/10:ℝ) by norm_num)
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,←one_div] at hg
  have hz := mul_le_mul_of_nonneg_left (hg.trans hh) (by positivity : (0:ℝ)≤3*x)
  rw [mul_one_div,div_le_iff₀ (by positivity)] at hz
  have hb := mul_le_mul_of_nonneg_right hu (show (0:ℝ)≤(n:ℝ)^14 by positivity)
  have ha : (x:ℝ)≤(n:ℝ)^15 := by linarith
  exact_mod_cast ha

theorem ochenta_dos (hR : CotaRhin) {n x y : ℕ} (hr : Rotacion n x y)
    (hx : 2^71≤x) (hm : ∀ i, x≤ iterar i x) : 82≤desacuerdos n x y := by
  by_cases hn : n<2^65
  · exact ochenta_dos_finito hr hx hm hn
  exact ochenta_dos_polinomio hr hx hm (minimo_por_rhin hR (by omega) (by omega) hr.vuelta hm)

#print axioms suma_ponderada
#print axioms dos_rangos
#print axioms ochenta_dos_finito
#print axioms ochenta_dos_polinomio
#print axioms minimo_por_rhin
#print axioms ochenta_dos
end Camaleonas
