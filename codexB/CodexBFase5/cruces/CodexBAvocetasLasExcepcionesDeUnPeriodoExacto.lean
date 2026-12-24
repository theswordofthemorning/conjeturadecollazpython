import CodexBAvocetasElFactorMinimoPorLaDerecha

/- Codex B · R1405 · Avocetas. A partir del mayor de los dos bordes la ausencia de socio menor es exactamente periódica. -/
namespace CodexBAvocetasLasExcepcionesDeUnPeriodoExacto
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
open CodexBAvocetasElSumandoDeLaColumna (ultimo par impar_ultimo)
open CodexBAvocetasLaPuntuacionDeCadaLlegada (puntos misma_fecha)
open CodexBAvocetasLaZonaDondeVencerExigeSerElegida (uniforme)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope valida crece)
open CodexBAvocetasUnIntervaloDeReunionesConUnMenor (borde inicial monotona)
open CodexBAvocetasElSufijoQuePagaElSumando (Paga sufijo)
open CodexBAvocetasTodoSufijoDeUnSocioMenorPierde (pierde comun)
open CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos (Superior alta sobre proxima prueba escala)
open CodexBAvocetasDondeUnIndiceElegidoNoPuedePerder (fuerza basta)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo valida_sup crece_sup)

def derecho (d : ℕ) := techo d*(d-3)/3

def margen (d : ℕ) := max (borde d) (derecho d)

theorem orden : Monotone derecho := by
  intro j d l
  exact Nat.div_le_div_right (Nat.mul_le_mul (crece_sup l) (Nat.sub_le_sub_right l 3))

theorem orden_max : Monotone margen :=
  fun _ _ l=>max_le_max (monotona l) (orden l)

theorem misma (h : margen d<n) : Vence d n ↔ Elegida d n := by
  rw [margen,borde,derecho] at h
  exact ⟨uniforme (valida d) (by omega),fun a=>basta (valida_sup d) a (by omega)⟩

theorem periodo (t : margen d<x) (u : margen d<y) (e : x%2^d=y%2^d) :
    Vence d x ↔ Vence d y := by
  rw [misma t,misma u,test d x,test d y,e]

end CodexBAvocetasLasExcepcionesDeUnPeriodoExacto
#print axioms CodexBAvocetasLasExcepcionesDeUnPeriodoExacto.orden
#print axioms CodexBAvocetasLasExcepcionesDeUnPeriodoExacto.orden_max
#print axioms CodexBAvocetasLasExcepcionesDeUnPeriodoExacto.misma
#print axioms CodexBAvocetasLasExcepcionesDeUnPeriodoExacto.periodo
