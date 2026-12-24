import CodexBAvocetasLaUnicaExcepcionEnElPeriodo

/- Codex B · R1409 · Avocetas. La repetición exacta por encima de uno equivale a cotejar una sola pareja por cada origen corto. -/
namespace CodexBAvocetasElUnoYLaPrimeraCopia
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
open CodexBAvocetasLaUnicaExcepcionEnElPeriodo (Coinciden pequeno siguiente varios)

theorem levanta (d n : ℕ) : Elegida d n ↔ Elegida d (n+2^d) := by
  rw [test d n,test d (n+2^d),Nat.add_mod_right]

theorem comprueba (g : margen d<2^d) : Coinciden d ↔
    ∀n≤margen d, 1<n → (Vence d n ↔ Vence d (n+2^d)) := by
  constructor
  · intro t n _ p
    exact (t n p).trans ((levanta d n).trans (t _ (by omega : 1<n+2^d)).symm)
  intro h
  exact pequeno fun n l a=>(h n l a).trans
    ((misma (by omega : margen d<n+2^d)).trans (levanta d n).symm)

theorem una (d : ℕ) : Vence d 1 := by
  intro k _ x e
  have a : ∀j, iterar j 0=0 := by
    intro j
    induction j with
    | zero => rw [iterar]
    | succ j ih => rw [iterar,show T 0=0 by rw [T];decide,ih]
  by_contra! b
  rw [show x=0 by omega,a] at e
  exact (BasesPadres.positivo d 1 (by decide)).ne e

theorem apartada (l : 2≤d) : ¬Elegida d 1 := by
  intro h
  have g := firme h.1 2 l
  have a : peso 2 1=1 := by rw [peso,peso,peso,T];decide
  rw [a] at g
  exact absurd g (by decide)

theorem falla (l : 2≤d) (a : Coinciden d) :
    Vence d 1 ∧ ¬Vence d (1+2^d) := by
  have p : 0<2^d := by positivity
  exact ⟨una d,fun h=>apartada l ((levanta d 1).mpr ((a _ (by omega)).mp h))⟩

end CodexBAvocetasElUnoYLaPrimeraCopia
#print axioms CodexBAvocetasElUnoYLaPrimeraCopia.levanta
#print axioms CodexBAvocetasElUnoYLaPrimeraCopia.comprueba
#print axioms CodexBAvocetasElUnoYLaPrimeraCopia.una
#print axioms CodexBAvocetasElUnoYLaPrimeraCopia.apartada
#print axioms CodexBAvocetasElUnoYLaPrimeraCopia.falla
