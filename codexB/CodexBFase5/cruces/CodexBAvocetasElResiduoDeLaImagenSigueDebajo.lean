import CodexBAvocetasElDescensoYLaHoraDelPrimerSocio

/- Codex B · R1537 · Avocetas. Si el origen está estrictamente por debajo de un múltiplo de dos a la k, su imagen queda estrictamente por debajo del mismo múltiplo de tres a su peso. -/
namespace CodexBAvocetasElResiduoDeLaImagenSigueDebajo
open Salidas (T iterar sumar)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasLaFechaDelSocioSePuedeCortar (Espera)
open CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta (Estima riesgos fuera)
open CodexBAvocetasUnCorteExplicitoParaCualquierPrecision (corte)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasLaMismaComparacionTrasElTraslado (equivale)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas opuestos)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElErrorDeLosPrimerosBits (diferencia)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLasPrimerasImagenesMaximas (salida antes pleno)
attribute [local irreducible] Reinicios.peso

theorem traslado (a : x<2^(k+1)*b) : T x<2^k*(3^(x%2)*b) := by
  rw [pow_succ',mul_assoc] at a
  rcases Nat.mod_two_eq_zero_or_one x with t|t
  · rw [T,t,pow_zero,one_mul]
    simp only [ite_true]
    omega
  rw [T,t,pow_one,mul_left_comm]
  split <;> omega

theorem bloque (a : x<2^k*b) : iterar k x<3^peso k x*b := by
  induction k generalizing x b with
  | zero => simpa [iterar,peso] using a
  | succ k ih =>
    have t := ih (traslado a)
    rw [iterar,peso,pow_add,mul_comm (3^(x%2)),mul_assoc]
    exact t

theorem corto (a : r<2^k) : iterar k r<3^peso k r := by
  simpa using bloque (b:=1) (by simpa using a : r<2^k*1)

theorem cero (k : ℕ) : peso k 0=0 := by
  induction k with
  | zero => rw [peso]
  | succ k ih =>
    rw [peso,show T 0=0 by rw [T];decide,ih]

end CodexBAvocetasElResiduoDeLaImagenSigueDebajo
#print axioms CodexBAvocetasElResiduoDeLaImagenSigueDebajo.traslado
#print axioms CodexBAvocetasElResiduoDeLaImagenSigueDebajo.bloque
#print axioms CodexBAvocetasElResiduoDeLaImagenSigueDebajo.corto
#print axioms CodexBAvocetasElResiduoDeLaImagenSigueDebajo.cero
