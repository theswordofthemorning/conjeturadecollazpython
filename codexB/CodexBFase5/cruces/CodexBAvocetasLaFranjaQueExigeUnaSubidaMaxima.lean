import CodexBAvocetasElResiduoDeLaImagenSigueDebajo

/- Codex B · R1538 · Avocetas. Toda entrada que imita el destino de d pasos impares está entre dos múltiplos consecutivos de la potencia que le falta en el peso. -/
namespace CodexBAvocetasLaFranjaQueExigeUnaSubidaMaxima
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
open CodexBAvocetasElResiduoDeLaImagenSigueDebajo (corto cero)

theorem franja (u : n+1=2^d*b) (e : iterar d z=iterar d n) :
    3^(d-peso d z)*n≤z ∧ z<3^(d-peso d z)*(n+1) := by
  have a : 3^peso d z*z+extra d z+2^d=3^d*(n+1) := by
    rw [←identidad,e,←Nat.mul_succ,Nat.succ_eq_add_one,salida u,u]
    ring
  have g := diferencia d z
  have t : 3^peso d z*3^(d-peso d z)=3^d := by
    rw [←pow_add,Nat.add_sub_of_le (pocos d z)]
  have v : 0<3^peso d z := by positivity
  constructor
  · apply Nat.le_of_mul_le_mul_left _ v
    rw [←mul_assoc,t]
    rw [Nat.mul_succ] at a
    omega
  refine Nat.lt_of_mul_lt_mul_left (show 3^peso d z*z<3^peso d z*(3^(d-peso d z)*(n+1)) from ?_)
  rw [←mul_assoc (3^peso d z),t]
  have p : 0<2^d := by positivity
  omega

theorem misma (u : n+1=2^d*b) (e : iterar d z=iterar d n) :
    ∃C>0,C*n≤z ∧ z<C*(n+1) := ⟨3^(d-peso d z),by positivity,franja u e⟩

end CodexBAvocetasLaFranjaQueExigeUnaSubidaMaxima
#print axioms CodexBAvocetasLaFranjaQueExigeUnaSubidaMaxima.franja
#print axioms CodexBAvocetasLaFranjaQueExigeUnaSubidaMaxima.misma
