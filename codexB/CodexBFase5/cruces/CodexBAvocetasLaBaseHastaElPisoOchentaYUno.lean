import CodexBAvocetasUnaPruebaDeDescensoAntesDelCorte

/- Codex B · R1399 · Avocetas. El núcleo verifica la llegada de los primeros 2349 positivos y basta comparar los dos bordes desde 81. -/
namespace CodexBAvocetasLaBaseHastaElPisoOchentaYUno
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
attribute [local irreducible] Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasCuandoElRecordBastaParaElIntervalo (necesaria)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo transfiere pareja)
open IgualdadIdentitaria (Identicos LlegaA1 llega_a_1_iff Collatz identicos_refl)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope valida crece)
open CodexBAvocetasUnIntervaloDeReunionesConUnMenor (borde inicial monotona cubre extiende)
open CodexBAvocetasLosVecinosDeLaFranjaDelMinimo (Pregunta Piso)
open CodexBAvocetasUnaListaEntreBordesAritmeticos (prefijo global)
open CodexBAvocetasCuandoElPrimerIndiceSuperaElBorde (vacia finito)
open CodexBAvocetasUnaPruebaDeDescensoAntesDelCorte (baja comprueba resuelve)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem borde_inicial : borde 81=2349 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem lista : comprueba 2348 81=true := by decide +kernel

theorem base : Intervalo (borde 81+1) := by
  rw [borde_inicial]
  exact resuelve lista

theorem desde (h : ∀d≥81,borde (d+1)<primero d) : Collatz :=
  (finito h).mpr base

end CodexBAvocetasLaBaseHastaElPisoOchentaYUno
#print axioms CodexBAvocetasLaBaseHastaElPisoOchentaYUno.borde_inicial
#print axioms CodexBAvocetasLaBaseHastaElPisoOchentaYUno.lista
#print axioms CodexBAvocetasLaBaseHastaElPisoOchentaYUno.base
#print axioms CodexBAvocetasLaBaseHastaElPisoOchentaYUno.desde
