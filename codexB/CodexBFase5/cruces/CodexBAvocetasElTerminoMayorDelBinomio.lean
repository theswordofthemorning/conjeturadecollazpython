import CodexBAvocetasDosCotasAlrededorDelMismoBinomial

/- Codex B · R1323 · Avocetas. Elegir como proporción el peso deseado coloca el máximo exactamente en ese peso. -/
namespace CodexBAvocetasElTerminoMayorDelBinomio
open CodexBAvocetasCuantasParejasHayEnLaLista (preguntas)
open CodexBAvocetasLasListasQueSeCuentan (records pendientes cotas)
open CodexBAvocetasElPrimerPesoQueCompensaLaAltura (umbral central ley suficiente piso techo posible positivo)
open CodexBAvocetasSinMargenDeAltura (factor minimo mismo_piso)
open CodexBAvocetasDosCotasAlrededorDelMismoBinomial (arriba ambas razon)
open Finset
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}

def termino (d w i : ℕ) := w^i*(d-w)^(d-i)*d.choose i

theorem relacion (l : i<d) (w : ℕ) :
    termino d w (i+1)*((i+1)*(d-w))=termino d w i*((d-i)*w) := by
  rw [termino,termino,pow_succ]
  calc
    _ = w^i*w*((d-w)^(d-(i+1))*(d-w))*(d.choose (i+1)*(i+1)) := by ring
    _ = _ := by
      rw [←pow_succ (d-w),show d-(i+1)+1=d-i by omega,Nat.choose_succ_right_eq]
      ring

theorem antes (l : i<w) (t : w<d) : termino d w i≤termino d w (i+1) := by
  have h : (i+1)*(d-w)≤(d-i)*w := by
    rw [mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  have v : 0<d-w := by omega
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<(i+1)*(d-w))
  rw [relacion (by omega : i<d)]
  exact Nat.mul_le_mul_left _ h

theorem despues (h : w≤ i) (l : i<d) : termino d w (i+1)≤termino d w i := by
  have t : (d-i)*w≤(i+1)*(d-w) := by
    rw [mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  have v : 0<d-w := by omega
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<(i+1)*(d-w))
  rw [relacion l]
  exact Nat.mul_le_mul_left _ t

theorem mayor (h : w<d) (l : i≤d) : termino d w i≤termino d w w := by
  rcases le_total i w with v|v
  · suffices t : ∀n, i≤n → n≤w → termino d w i≤termino d w n from t _ v le_rfl
    intro n a
    induction n, a using Nat.le_induction with
    | base => exact fun _=>le_rfl
    | succ n a ih => exact fun b=>(ih (by omega)).trans (antes (by omega) h)
  induction i, v using Nat.le_induction with
  | base => exact le_rfl
  | succ i v ih => exact (despues v (by omega)).trans (ih (by omega))

end CodexBAvocetasElTerminoMayorDelBinomio
#print axioms CodexBAvocetasElTerminoMayorDelBinomio.relacion
#print axioms CodexBAvocetasElTerminoMayorDelBinomio.antes
#print axioms CodexBAvocetasElTerminoMayorDelBinomio.despues
#print axioms CodexBAvocetasElTerminoMayorDelBinomio.mayor
