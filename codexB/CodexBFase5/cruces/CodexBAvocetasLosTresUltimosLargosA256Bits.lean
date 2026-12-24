import CodexBAvocetasLosTresUltimosLargosA44Bits

/- Codex B · R1759 · Avocetas. El último largo para cada una de las tres franjas a 256 bits. -/
namespace CodexBAvocetasLosTresUltimosLargosA256Bits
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
set_option exponentiation.threshold 512

theorem vacia256 : lista (2^256) 3 265=[] := by decide +kernel

theorem noveno256 : Ultima true (1/9) (2^256) 258 := by
  refine certifica (y:=80715787153673778431863533433538146106693524772539841649803336900743526243323)
    (i:=256) (K:=1) (by decide) (by decide) ?_ (by decide)
    (by norm_num) (by decide) ?_ (by decide) vacia256
  · decide +kernel
  decide +kernel

theorem octavo256 : Ultima false (1/8) (2^256) 261 := by
  refine certifica (y:=61627626470425942830434146622014077527053681440420815939115727490459029625851)
    (i:=259) (K:=2) (by decide) (by decide) ?_ (by decide)
    (by norm_num) (by decide) ?_ (by decide) vacia256
  · decide +kernel
  decide +kernel

theorem doble256 : Ultima true (2/9) (2^256) 264 := by
  refine certifica (y:=566106582425685685625397076151981720274520818246913045244968201032063409147)
    (i:=262) (K:=3) (by decide) (by decide) ?_ (by decide)
    (by norm_num) (by decide) ?_ (by decide) vacia256
  · decide +kernel
  decide +kernel

end CodexBAvocetasLosTresUltimosLargosA256Bits
#print axioms CodexBAvocetasLosTresUltimosLargosA256Bits.vacia256
#print axioms CodexBAvocetasLosTresUltimosLargosA256Bits.noveno256
#print axioms CodexBAvocetasLosTresUltimosLargosA256Bits.octavo256
#print axioms CodexBAvocetasLosTresUltimosLargosA256Bits.doble256
