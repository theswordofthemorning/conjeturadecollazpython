import CodexBAvocetasLaCotaPolinomicaDeLaRazon

/- Codex B · R1397 · Avocetas. Bajo la cota de Rhin cada pregunta hasta la altura d menos uno se decide dentro de la primera franja polinómica. -/
namespace CodexBAvocetasUnaBusquedaPolinomicaEnLaAltura
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasGanarPorLaPendiente (Domina producto)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Elegida Menor test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda raiz corta_menor)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence no_baja copia_menor)
open CodexBAvocetasElPrimerIndiceElegido (primero marca menos creciente positivo)
open CodexBAvocetasCuantoTiempoEsperaElPrimerIndice (umbral)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa previa origen)
open CodexBAvocetasLasCopiasAltasSonLasMenores (precede)
open CodexBAvocetasLaHipotesisDeRhinParaElCorte (Rhin entera)
open CodexBAvocetasCuandoElRecordBastaParaElIntervalo (necesaria)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo transfiere pareja)
open IgualdadIdentitaria (Identicos LlegaA1 llega_a_1_iff Collatz identicos_refl)
open CodexBAvocetasElCocienteDeUnaDiferencia (Razon mayor alcanza queda prueba baja)
open CodexBAvocetasLaVentajaDeUnRivalMasRapido (escala)
open CodexBAvocetasElCosteDePerderSinUnSocioMenor (pequeno)
open CodexBAvocetasLaZonaDondeVencerExigeSerElegida (mayor_que uniforme ventana)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (factor tope minimo valida crece)
open CodexBAvocetasUnIntervaloDeReunionesConUnMenor (borde inicial monotona cubre extiende)
open CodexBAvocetasLosVecinosDeLaFranjaDelMinimo (Pregunta Piso exige avanza escalon)
open CodexBAvocetasUnaListaEntreBordesAritmeticos (prefijo global)
open CodexBAvocetasCuandoElPrimerIndiceSuperaElBorde (vacia finito)
open CodexBAvocetasLaCotaPolinomicaDeLaRazon (grado)

open CodexBAvocetasUnConcursoEnUnIntervaloFinito (Caja)
open CodexBAvocetasUnaFranjaDeUnTercioDelPeso (comun)

theorem longitud (h : Rhin) (d : ℕ) : 3*borde d≤d^15 := by
  rcases Nat.eq_zero_or_pos d with a|a
  · subst d; decide
  rw [borde,pow_succ]
  exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_right d (grado h a))

theorem dentro (h : Rhin) (p : Pregunta j n) (l : j<d) : 3*n≤d^15 :=
  (Nat.mul_le_mul_left 3 (p.2.2.1.trans (monotona l))).trans (longitud h _)

theorem lectura (l : j<d) :
    Pregunta j n ↔ 1<n ∧ borde j<n ∧ n≤borde (j+1) ∧ Caja (borde d+d/3) j n := by
  unfold Pregunta
  refine and_congr_right fun _=>and_congr_right fun _=>and_congr_right fun a=>?_
  exact (comun (a.trans (monotona l)) l.le).symm

theorem cierre (h : Rhin) (v : ∀d≥D, (d+1)^15<3*primero d) :
    Collatz ↔ Intervalo (borde D+1) := by
  apply finito
  intro d l
  exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (longitud h _) (v d l))

end CodexBAvocetasUnaBusquedaPolinomicaEnLaAltura
#print axioms CodexBAvocetasUnaBusquedaPolinomicaEnLaAltura.longitud
#print axioms CodexBAvocetasUnaBusquedaPolinomicaEnLaAltura.dentro
#print axioms CodexBAvocetasUnaBusquedaPolinomicaEnLaAltura.lectura
#print axioms CodexBAvocetasUnaBusquedaPolinomicaEnLaAltura.cierre
