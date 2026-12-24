import CodexBAvocetasDondeAumentaLaPendiente

/- Codex B · R1456 · Avocetas. La diferencia de cardinales de dos mapas vecinos se estabiliza o aumenta en uno cada paso. El segundo caso equivale a añadir una clase de fuga. -/
namespace CodexBAvocetasLaDiferenciaEntreDosIntervalos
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
open CodexBAvocetasLaListaFinalDeLosEstrenos (finales finalista queda fija)
open CodexBAvocetasLaPendienteEnteraDeCadaMapa (pendiente inferior afin cero sin_fuga)
open CodexBAvocetasElRelevoDentroDeCadaClase (conserva entra reemplaza)
open CodexBAvocetasElCambioExactoDeLaLista (igual agrega cambia)
open CodexBAvocetasDondeAumentaLaPendiente (Primera primera aumenta)

theorem mono (l : L≤M) : mapa L d⊆mapa M d := by
  intro y a
  obtain ⟨n,p,q,j,t,rfl⟩ := dentro a
  exact esta p (q.trans l) t

noncomputable def diferencia (L d : ℕ) := (mapa (L+1) d).card-(mapa L d).card

theorem si_nueva (a : Primera (L+1)) (d : ℕ) : diferencia L d=d := by
  have v := a.1
  have h : Set.InjOn (fun j=>iterar j (L+1)) ↑(range d) :=
    fun _ _ _ _ e=>v e
  let r := (range d).image fun j=>iterar j (L+1)
  have b : Disjoint (mapa L d) r := by
    apply disjoint_left.mpr
    intro y g c
    obtain ⟨n,p,q,j,t,e⟩ := dentro g
    obtain ⟨k,_,f⟩ := mem_image.mp c
    have z := a.2 n p ((shortcut ..).mpr ⟨j,k,e.trans f.symm⟩)
    omega
  have u : mapa (L+1) d=mapa L d∪r := by
    apply Subset.antisymm
    · intro y g
      obtain ⟨n,p,q,j,t,rfl⟩ := dentro g
      rcases eq_or_lt_of_le q with e|e
      · subst n
        exact mem_union.mpr (Or.inr (mem_image.mpr ⟨j,mem_range.mpr t,rfl⟩))
      exact mem_union.mpr (Or.inl (esta p (by omega : n≤L) t))
    intro y g
    rcases mem_union.mp g with e|e
    · exact mono (Nat.le_succ L) e
    obtain ⟨j,t,rfl⟩ := mem_image.mp e
    exact esta (Nat.succ_pos _) le_rfl (mem_range.mp t)
  have c : r.card=d := (card_image_of_injOn h).trans (card_range _)
  rw [diferencia,u,card_union_of_disjoint b,c]
  omega

theorem si_antigua (a : ¬Primera (L+1)) :
    ∃D,∀d≥D,diferencia L d=diferencia L D := by
  obtain ⟨s,b⟩ := afin L
  obtain ⟨t,h⟩ := afin (L+1)
  let D := max s t
  refine ⟨D,?_⟩
  intro d l
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [diferencia,diferencia,h D (le_max_right ..),b D (le_max_left ..),
    CodexBAvocetasDondeAumentaLaPendiente.conserva a]
  omega

end CodexBAvocetasLaDiferenciaEntreDosIntervalos
#print axioms CodexBAvocetasLaDiferenciaEntreDosIntervalos.mono
#print axioms CodexBAvocetasLaDiferenciaEntreDosIntervalos.si_nueva
#print axioms CodexBAvocetasLaDiferenciaEntreDosIntervalos.si_antigua
