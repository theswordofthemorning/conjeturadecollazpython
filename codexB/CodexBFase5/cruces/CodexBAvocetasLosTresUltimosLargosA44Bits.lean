import CodexBAvocetasUnaPruebaFinitaDelUltimoLargo

/- Codex B · R1758 · Avocetas. El último largo para cada una de las tres franjas a 44 bits. -/
namespace CodexBAvocetasLosTresUltimosLargosA44Bits
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad ultimo)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (coste)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite siguiente Ras)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay domina_coste)
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (total gasto avanza)
open CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas (cargo)
open CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores (pierde)
open CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido (mirar correcto)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasLeerLaGuiaYLlevarElCosteConPotenciasEnteras (paso_guia impar potencia nuevo sube cobro)
open CodexBAvocetasElBitSiguienteDeCadaRepresentante (Nodo estado rama bit)
open CodexBAvocetasUnaDeLasDosRamasConservaAlEnteroEstudiado (avanza_nodo inicial)
open CodexBAvocetasUnaListaCalculableParaCadaAlturaYCadaPresupuesto (Vivo lee lista hasta conserva)
open CodexBAvocetasUnPrefijoSoloControlaTodosLosLargosPosteriores (Menor Cerrada todas)
open CodexBAvocetasLosDosEnterosQueDanElMaximoDeCadaLargo (guia posicion ganador maximo)
open CodexBAvocetasComprobarLaPerdidaSinEnumerarLosOrigenesDeLaGuia (medida delta cierta juicio Condicion equivalente relaja)
open CodexBAvocetasUnaPruebaFinitaDelUltimoLargo (prueba Ultima certifica)

set_option maxHeartbeats 16000000
set_option maxRecDepth 30000

theorem vacia44 : lista (2^44) 3 53=[] := by decide +kernel

theorem noveno44 : Ultima true (1/9) (2^44) 47 := by
  refine certifica (y:=737824103419)
    (i:=45) (K:=1) (by decide) (by decide) ?_ (by decide)
    (by norm_num) (by decide) ?_ (by decide) vacia44
  · decide +kernel
  decide +kernel

theorem octavo44 : Ultima false (1/8) (2^44) 48 := by
  refine certifica (y:=737824103419)
    (i:=46) (K:=2) (by decide) (by decide) ?_ (by decide)
    (by norm_num) (by decide) ?_ (by decide) vacia44
  · decide +kernel
  decide +kernel

theorem doble44 : Ultima true (2/9) (2^44) 51 := by
  refine certifica (y:=1485685283835)
    (i:=49) (K:=3) (by decide) (by decide) ?_ (by decide)
    (by norm_num) (by decide) ?_ (by decide) vacia44
  · decide +kernel
  decide +kernel

end CodexBAvocetasLosTresUltimosLargosA44Bits
#print axioms CodexBAvocetasLosTresUltimosLargosA44Bits.vacia44
#print axioms CodexBAvocetasLosTresUltimosLargosA44Bits.noveno44
#print axioms CodexBAvocetasLosTresUltimosLargosA44Bits.octavo44
#print axioms CodexBAvocetasLosTresUltimosLargosA44Bits.doble44
