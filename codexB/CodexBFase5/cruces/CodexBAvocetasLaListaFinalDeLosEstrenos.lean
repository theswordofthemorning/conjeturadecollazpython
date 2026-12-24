import CodexBAvocetasUnoPorClaseDeFuga

/- Codex B · R1450 · Avocetas. Al fijar el intervalo, los orígenes que estrenan se estabilizan simultáneamente en una lista con un representante por clase de fuga. -/
namespace CodexBAvocetasLaListaFinalDeLosEstrenos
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
open CodexBAvocetasCerrarSinPedirSocioMenor (Completo sin_activos completo criterio franja)
open CodexBAvocetasElUltimoFondoEnElIntervalo (Siempre caracter libre distinto)
open CodexBAvocetasUnoPorClaseDeFuga (visita_clase detecta)

open Classical in
noncomputable def finales (L : ℕ) := (Icc 1 L).filter (Siempre L)

theorem finalista : n∈finales L ↔ Siempre L n := by
  classical
  rw [finales,mem_filter]
  exact ⟨And.right,fun a=>⟨mem_Icc.mpr ⟨(a 0).1,(a 0).2.1⟩,a⟩⟩

theorem queda (L d : ℕ) : finales L⊆activos L d :=
  fun _ a=>miembro.mpr (finalista.mp a d)

theorem decide_origen (L n : ℕ) : ∃D,∀d≥D,(Nuevo L d n ↔ Siempre L n) := by
  by_cases a : Siempre L n
  · exact ⟨0,fun d _=>⟨fun _=>a,fun _=>a d⟩⟩
  unfold Siempre at a
  push Not at a
  obtain ⟨D,t⟩ := a
  exact ⟨D,fun d l=>⟨fun h=>False.elim (t (prefijo h l)),fun h=>h d⟩⟩

theorem conjunto (L M : ℕ) : ∃D,∀d≥D,∀n≤M,(Nuevo L d n ↔ Siempre L n) := by
  induction M with
  | zero =>
    obtain ⟨D,t⟩ := decide_origen L 0
    exact ⟨D,fun d l n a=>by rw [show n=0 by omega];exact t d l⟩
  | succ M ih =>
    obtain ⟨D,t⟩ := ih
    obtain ⟨K,a⟩ := decide_origen L (M+1)
    refine ⟨max D K,fun d l n p=>?_⟩
    rcases eq_or_lt_of_le p with r|r
    · subst n;exact a d (by omega)
    exact t d (by omega) _ (by omega)

theorem fija (L : ℕ) : ∃D,∀d≥D,activos L d=finales L := by
  obtain ⟨D,v⟩ := conjunto L L
  refine ⟨D,fun d l=>Subset.antisymm ?_ (queda L d)⟩
  intro n a
  have b := miembro.mp a
  exact finalista.mpr ((v d l n b.2.1).mp b)

end CodexBAvocetasLaListaFinalDeLosEstrenos
#print axioms CodexBAvocetasLaListaFinalDeLosEstrenos.finalista
#print axioms CodexBAvocetasLaListaFinalDeLosEstrenos.queda
#print axioms CodexBAvocetasLaListaFinalDeLosEstrenos.decide_origen
#print axioms CodexBAvocetasLaListaFinalDeLosEstrenos.conjunto
#print axioms CodexBAvocetasLaListaFinalDeLosEstrenos.fija
