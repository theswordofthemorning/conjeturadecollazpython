import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Aritmética del corte en registros. Los supuestos son las dos
desviaciones del peso, la de los pares y la condición de máximo. -/
namespace MargenDeRachas
open Real Finset
noncomputable section
variable {m s q l L a w v u : ℝ}

theorem escala (hm : 100000 ≤ m) (hs : m/100 ≤ s) :
    √(m*s) ≤ 10*s := by
  have hp : 0 ≤ s := by linarith
  apply Real.sqrt_le_iff.mpr
  have b := mul_le_mul_of_nonneg_right (show m ≤ 100*s by linarith) hp
  exact ⟨by positivity, by nlinarith⟩

theorem ventana
    (hm : 100000 ≤ m) (hs : m/100 ≤ s)
    (hL : 1.5849 ≤ L) (hU : L ≤ 1.585)
    (hl : s-1 ≤ l) (hs' : l ≤ s) (hq : 0 ≤ q) (hql : q ≤ l)
    (ha : a ≤ l/2 + √(m*s)/512) (hw : q/2 - √(m*s)/512 ≤ w)
    (hv : (q-1)/4 - 1.415 * √(m*s)/512 ≤ v)
    (he : u = q-L*w) (hmax : l-L*a ≤ u) :
    0.175*s ≤ u ∧ u ≤ 0.24*s ∧ 6/5*u - 0.0065*√(m*s) - 1/4 ≤ v := by
  have hl0 : 0 ≤ l := hq.trans hql
  have hp : 0 ≤ L := by linarith
  have z := Real.sqrt_nonneg (m*s)
  have c := escala hm hs
  have ca := mul_le_mul_of_nonneg_left ha hp
  have cw := mul_le_mul_of_nonneg_left hw hp
  have cl := mul_le_mul_of_nonneg_right hU hl0
  have cq := mul_le_mul_of_nonneg_right hL hq
  have cz := mul_le_mul_of_nonneg_right hU z
  have low : 0.2075*l - 1.585*√(m*s)/512 ≤ u := by
    linarith only [ca,cl,cz,hmax]
  have high : u ≤ 0.20755*q + 1.585*√(m*s)/512 := by
    linarith only [cw,cq,cz,he]
  exact ⟨by linarith only [hm,hs,hl,low,c], by linarith only [high,c,hql,hs',hm,hs],
    by linarith only [hq,hv,z,high]⟩

theorem raiz (hm : 0 ≤ m) (hs : 0 ≤ s) (hu : 0.175*s ≤ u) :
    √(m*(s-u)) ≤ 0.91 * √(m*s) := by
  apply Real.sqrt_le_iff.mpr
  have e := Real.sq_sqrt (mul_nonneg hm hs)
  have e' := mul_le_mul_of_nonneg_left hu hm
  refine ⟨by positivity, ?_⟩
  nlinarith only [e,e',mul_nonneg hm hs]

end
end MargenDeRachas

#print axioms MargenDeRachas.ventana
#print axioms MargenDeRachas.raiz
