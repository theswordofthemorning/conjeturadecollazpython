import CodexBAvocetasUnMargenPolinomicoParaElPeriodo

/- Codex B · R1408 · Avocetas. Para eliminar todo el margen por encima del uno basta revisar el tramo corto y encadenar comparaciones de bordes. -/
namespace CodexBAvocetasLaUnicaExcepcionEnElPeriodo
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
open CodexBAvocetasLasExcepcionesDeUnPeriodoExacto (derecho margen orden orden_max misma periodo)
open CodexBAvocetasLaHipotesisDeRhinParaElCorte (Rhin)
open CodexBAvocetasLasCopiasAltasSonLasMenores (precede)

def Coinciden (d : ℕ) := ∀n,1<n → (Vence d n ↔ Elegida d n)

theorem pequeno (a : ∀n≤margen d, 1<n → (Vence d n ↔ Elegida d n)) : Coinciden d := by
  intro n p
  rcases le_or_gt n (margen d) with t|t
  · exact a n t p
  exact misma t

theorem siguiente (t : Coinciden d) (a : margen (d+1)<primero d) :
    Coinciden (d+1) := by
  intro n p
  constructor
  · intro h
    have b := (t n p).mp (precede h (Nat.le_succ d))
    exact (misma (a.trans_le (menos b))).mp h
  intro v
  exact (misma (a.trans_le (menos (hereda v (Nat.le_succ d))))).mpr v

theorem varios (t : Coinciden d) (l : d≤k) (a : margen k<primero d) : Coinciden k := by
  induction k, l using Nat.le_induction with
  | base => exact t
  | succ k h ih =>
    have b := lt_of_le_of_lt (orden_max (Nat.le_succ k)) a
    exact siguiente (ih b) (a.trans_le (creciente h))

theorem identidad (t : Coinciden d) (a : 1<x) (b : 1<y) (g : x%2^d=y%2^d) :
    Vence d x ↔ Vence d y := by
  rw [t x a,t y b,test d x,test d y,g]

end CodexBAvocetasLaUnicaExcepcionEnElPeriodo
#print axioms CodexBAvocetasLaUnicaExcepcionEnElPeriodo.pequeno
#print axioms CodexBAvocetasLaUnicaExcepcionEnElPeriodo.siguiente
#print axioms CodexBAvocetasLaUnicaExcepcionEnElPeriodo.varios
#print axioms CodexBAvocetasLaUnicaExcepcionEnElPeriodo.identidad
