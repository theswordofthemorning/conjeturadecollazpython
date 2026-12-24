import CodexBAvocetasLosEstrenosCuentanElCrecimiento

/- Codex B · R1446 · Avocetas. La desaparición de los estrenos en una sola fecha equivale a que el mapa ya contenga todas las visitas futuras. -/
namespace CodexBAvocetasCerrarSinPedirSocioMenor
open Salidas (T iterar sumar)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence precede)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias (Alcanza misma_clase positiva_x)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo visita)
open IgualdadIdentitaria (Identicos identicos_refl identicos_symm identicos_trans Collatz)
open CodexBIdentidad (shortcut)
open CodexBAvocetasLaRespuestaFinalDeTodasLasCopias (Fondo)
open CodexBAvocetasElMinimoEnteroDeLasLlegadas (minimo visita_min acota)
open CodexBAvocetasCuandoUnaLlegadaSeAdelanta (temprano)
open CodexBAvocetasUnOrigenPermanentePorCuencaCiclica (otra)
open CodexBAvocetasElSiguienteDeUnaClase (siguiente llega fondo tras exacto fijo)
open CodexBAvocetasElSumandoDeLaColumna (ultimo)
open CodexBAvocetasUnIntervaloDeTresMediosSinGanadores (fin Franja Copia cubre agota)
open CodexBAvocetasElRecintoDeUnaFranja (recinto zona bajo visita_corta)
open CodexBAvocetasLasCopiasPierdenEnLaPrimeraVuelta (Repite)
open CodexBAvocetasElPasoAnteriorALaVuelta (Hasta)
open CodexBAvocetasElTestDeUnaVueltaComun (bases una)
open CodexBAvocetasElCardinalYaBasta (cerrado)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasQuienEstrenaUnVertice (Nuevo prefijo unico inicio sale impar alto)
open CodexBAvocetasElMapaAntesDelCorte (mapa esta dentro crece coincide)
open CodexBAvocetasUnOrigenPorCadaVerticeNuevo (fuera existe)
open CodexBAvocetasLosEstrenosCuentanElCrecimiento (activos miembro reduce cantidad)

def Completo (L d : ℕ) := ∀n,0<n → n≤L → ∀j,iterar j n∈mapa L d

theorem sin_activos (a : Completo L d) : activos L d=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro n t
  have v := miembro.mp t
  exact fuera v (a n v.1 v.2.1 d)

theorem despues (t : activos L d=∅) (u : d≤j) : activos L j=∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ a=>eq_empty_iff_forall_notMem.mp t _ (reduce u a)

theorem completo (t : activos L d=∅) : Completo L d := by
  have m (j : ℕ) (u : d≤j) : mapa L j=mapa L d := by
    induction j,u using Nat.le_induction with
    | base => rfl
    | succ j u ih =>
      have a := cantidad L j
      rw [despues t u,card_empty,add_zero] at a
      exact (eq_of_subset_of_card_le (crece (Nat.le_succ j)) a.le).symm.trans ih
  intro n p l j
  have a := esta p l (show j<d+j+1 by omega)
  rwa [m _ (by omega)] at a

theorem criterio : Completo L d ↔ activos L d=∅ := ⟨sin_activos,completo⟩

theorem franja (a : 0<d) (h : Franja M d) : Completo (fin M) d := by
  apply completo
  apply eq_empty_iff_forall_notMem.mpr
  intro n t
  have v := miembro.mp t
  exact h n (alto v a) v.2.1 v.2.2.1

end CodexBAvocetasCerrarSinPedirSocioMenor
#print axioms CodexBAvocetasCerrarSinPedirSocioMenor.sin_activos
#print axioms CodexBAvocetasCerrarSinPedirSocioMenor.despues
#print axioms CodexBAvocetasCerrarSinPedirSocioMenor.completo
#print axioms CodexBAvocetasCerrarSinPedirSocioMenor.criterio
#print axioms CodexBAvocetasCerrarSinPedirSocioMenor.franja
