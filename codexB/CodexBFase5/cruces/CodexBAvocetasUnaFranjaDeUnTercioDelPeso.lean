import CodexBAvocetasUnConcursoEnUnIntervaloFinito

/- Codex B · R1381 · Avocetas. La comparación en el intervalo con ese margen decide la elección sin recurrir a copias altas. -/
namespace CodexBAvocetasUnaFranjaDeUnTercioDelPeso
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

theorem exacta (h : Caja B d n) (l : n+peso d n/3≤B) : Elegida d n := by
  induction d with
  | zero => exact raiz _
  | succ d ih =>
    have p : peso d n≤peso (d+1) n := by
      rw [CodexBAvocetasLaFirmaDelSufijo.partes]
      omega
    have a := ih (inicio h (Nat.le_succ _)) (by omega)
    refine ⟨?_,desempata (by omega) h⟩
    intro k t x e
    by_contra! b
    have q := (cerca (previa a) e b.le).trans l
    exact b.not_ge (h.1 k t x q e)

theorem lectura (l : n+peso d n/3≤B) : Caja B d n ↔ Elegida d n :=
  ⟨fun h=>exacta h l,fun h=>reduce h B⟩

theorem comun (h : n≤M) (l : d≤K) :
    Caja (M+K/3) d n ↔ Elegida d n := by
  have := pocos d n
  exact lectura (by omega)

end CodexBAvocetasUnaFranjaDeUnTercioDelPeso
#print axioms CodexBAvocetasUnaFranjaDeUnTercioDelPeso.exacta
#print axioms CodexBAvocetasUnaFranjaDeUnTercioDelPeso.lectura
#print axioms CodexBAvocetasUnaFranjaDeUnTercioDelPeso.comun
