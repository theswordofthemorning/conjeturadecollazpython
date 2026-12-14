/- El precio en milésimas cubre la duración de dos tramos y la
   altura con que se inicia el resto del recorrido. -/
import FactoresPareja
namespace Camaleonas
open Salidas TresUnos Real

variable {P h p q k : ℕ}

theorem precio_cubre (hh : 0<h) (hp : p≤h) (hq : q≤h) (hne : p≠q)
    (ha : p≤631*h/1000+radioPeso P (2*P-2*(k+1)))
    (hb : q≤631*h/1000+radioPeso P (2*P-2*(k+1)+1)) :
    1000+1000*factorVentana h p+precioParejas P (min h 128) k*factorVentana h p*factorVentana h q ≤
      (precioParejas P (min h 128) (k+1):ℝ) := by
  let g := min h 128
  let i := 2*P-2*(k+1)
  let E := (escalaPeso g:ℝ)
  have hg : 0<g := lt_min hh (by decide)
  have he : 0<E := by unfold E; exact_mod_cast escala_pos hg
  have hu : factorVentana h p*E ≤ (primeraPeso P g i:ℝ) := factor_tope hh hp ha
  have hv : factorVentana h p*E*(factorVentana h q*E) ≤ (parejaPeso P g i:ℝ) :=
    factor_pareja hh hp hq hne ha hb
  have hf : 1000*(E*E)+1000*(primeraPeso P g i:ℝ)*E+
      (parejaPeso P g i:ℝ)*precioParejas P g k ≤ (precioParejas P g (k+1):ℝ)*(E*E) := by
    unfold E
    exact_mod_cast redondear_precio (P:=P) hg k
  have hu' := mul_le_mul_of_nonneg_right hu he.le
  have hv' := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) (precioParejas P g k))
  change 1000+1000*factorVentana h p+precioParejas P g k*factorVentana h p*factorVentana h q ≤
    (precioParejas P g (k+1):ℝ)
  apply le_of_mul_le_mul_right _ (mul_pos he he)
  linarith only [hu',hv',hf]

theorem precio_uno (hh : 0<h) (hp : p≤h)
    (ha : p≤631*h/1000+radioPeso P (2*P-2*(k+1))) :
    1000+1000*factorVentana h p≤(precioParejas P (min h 128) (k+1):ℝ) := by
  let g := min h 128
  let i := 2*P-2*(k+1)
  let E := (escalaPeso g:ℝ)
  have hg : 0<g := lt_min hh (by decide)
  have he : 0<E := by unfold E; exact_mod_cast escala_pos hg
  have hu : factorVentana h p*E ≤ (primeraPeso P g i:ℝ) := factor_tope hh hp ha
  have hf : 1000*(E*E)+1000*(primeraPeso P g i:ℝ)*E+
      (parejaPeso P g i:ℝ)*precioParejas P g k ≤ (precioParejas P g (k+1):ℝ)*(E*E) := by
    unfold E
    exact_mod_cast redondear_precio (P:=P) hg k
  have hu' := mul_le_mul_of_nonneg_right hu he.le
  have hv : 0≤(parejaPeso P g i:ℝ)*precioParejas P g k := by positivity
  change 1000+1000*factorVentana h p≤(precioParejas P g (k+1):ℝ)
  apply le_of_mul_le_mul_right _ (mul_pos he he)
  linarith only [hu',hv,hf]

theorem unir_pareja {A B C u v w P Q r t : ℝ} (ha : 0≤A) (hp : 0≤P) (ht : 0≤t)
    (hu : u≤A) (hb : B≤r*A) (hv : v≤B) (hc : C≤t*B) (hw : 1000*w≤P*C)
    (hq : 1000+1000*r+P*r*t≤Q) : 1000*(u+v+w)≤Q*A := by
  have hct := hc.trans (mul_le_mul_of_nonneg_left hb ht)
  have hwt := hw.trans (mul_le_mul_of_nonneg_left hct hp)
  linarith only [hu,hv,hb,hwt,mul_le_mul_of_nonneg_right hq ha]

#print axioms precio_cubre
#print axioms precio_uno
end Camaleonas
