import CodexBAvocetasUnaFranjaDeUnTercioDelPeso

/- Codex B · R1382 · Avocetas. El piso hasta M se decide mirando las trayectorias de los primeros M más la franja. -/
namespace CodexBAvocetasLeerElMinimoPorDebajoDeUnTecho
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
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa previa tercios origen)
open CodexBAvocetasLosRivalesQuePuedenGanar (cerca radio)
open CodexBAvocetasUnConcursoEnUnIntervaloFinito (Caja reduce inicio desempata)
open CodexBAvocetasUnaFranjaDeUnTercioDelPeso (exacta lectura comun)

theorem corte (p : 0<d) (l : d≤K) :
    M<primero d ↔ ∀x≤M, 0<x → ¬Caja (M+K/3) d x := by
  rw [umbral]
  refine ⟨fun h x a _ v=>h x a ((comun a l).mp v),?_⟩
  intro h x a t
  have q := positivo p
  have := menos t
  exact h x a (by omega) (reduce t _)

theorem testigo (t : Caja B d n) (l : n+peso d n/3≤B)
    (h : ∀x<n, ¬Caja B d x) : primero d=n := by
  have r := menos (exacta t l)
  exact r.antisymm (le_of_not_gt fun v=>h _ v (reduce (marca d).2 _))

theorem sin_margen (h : ∀x≤M, ¬Caja M d x) : M<primero d :=
  (umbral ..).mpr (fun x l t=>h x l (reduce t _))

end CodexBAvocetasLeerElMinimoPorDebajoDeUnTecho
#print axioms CodexBAvocetasLeerElMinimoPorDebajoDeUnTecho.corte
#print axioms CodexBAvocetasLeerElMinimoPorDebajoDeUnTecho.testigo
#print axioms CodexBAvocetasLeerElMinimoPorDebajoDeUnTecho.sin_margen
