import CodexBAvocetasElMejorDeUnDestinoHastaHoy

/- Codex B · R1385 · Avocetas. Para decidir si un origen sigue en concurso basta comparar las llegadas de quienes aún estaban en él la víspera. -/
namespace CodexBAvocetasUnicamenteLasLlegadasVivas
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
open CodexBAvocetasLaVentajaDeUnPesoMenor (estricto)
open CodexBAvocetasLaPuntuacionDeCadaLlegada (puntos ahora escala misma_fecha)
open CodexBAvocetasElMejorDeUnDestinoHastaHoy (Llega Mejor elige conserva)

theorem mejor (a : n≤B) (h : Caja B d n) : Mejor B d (iterar d n) d n := by
  refine ⟨⟨le_rfl,a,rfl⟩,fun k x t=>?_⟩
  have b := (escala t.1 (le_refl d)).mpr (h.1 k t.1 x t.2.1 t.2.2)
  refine ⟨b,fun e=>?_⟩
  have r := misma_fecha e
  have l := t.1.antisymm r.1
  subst k
  exact h.2 x t.2.1 r.2 t.2.2

def Sigue (B d n : ℕ) :=
  ∀k x, Llega B d (iterar d n) k x → Caja B (k-1) x →
    puntos d k x≤puntos d d n ∧ (puntos d k x=puntos d d n → n≤x)

theorem poda (a : n≤B) : Caja B d n ↔ Sigue B d n := by
  constructor
  · exact fun h k x t _=>(mejor a h).2 k x t
  intro h
  obtain ⟨k,x,t⟩ := elige (show Llega B d (iterar d n) d n from ⟨le_rfl,a,rfl⟩)
  have b := h k x t.1 (inicio (conserva t) (Nat.sub_le ..))
  refine conserva (show Mejor B d (iterar d n) d n from ⟨⟨le_rfl,a,rfl⟩,?_⟩)
  intro j z l
  have c := t.2 j z l
  exact ⟨c.1.trans b.1,fun e=>(b.2 (by omega)).trans (c.2 (by omega))⟩

end CodexBAvocetasUnicamenteLasLlegadasVivas
#print axioms CodexBAvocetasUnicamenteLasLlegadasVivas.mejor
#print axioms CodexBAvocetasUnicamenteLasLlegadasVivas.poda
