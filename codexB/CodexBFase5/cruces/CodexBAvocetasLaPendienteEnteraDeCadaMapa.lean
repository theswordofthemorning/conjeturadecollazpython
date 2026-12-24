import CodexBAvocetasLaListaFinalDeLosEstrenos

/- Codex B · R1451 · Avocetas. Desde algún corte el cardinal del mapa es una función afín de la fecha. La pendiente cuenta las clases de fuga presentes. -/
namespace CodexBAvocetasLaPendienteEnteraDeCadaMapa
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

noncomputable def pendiente (L : ℕ) := (finales L).card

theorem inferior (L d j : ℕ) :
    (mapa L d).card+j*pendiente L≤(mapa L (d+j)).card := by
  induction j with
  | zero => simp
  | succ j ih =>
    have l : pendiente L≤(activos L (d+j)).card := card_le_card (queda L _)
    rw [Nat.succ_mul,←Nat.add_assoc,←Nat.add_assoc d j 1,cantidad]
    exact Nat.add_le_add ih l

theorem afin (L : ℕ) : ∃D,∀d≥D,∀j,
    (mapa L (d+j)).card=(mapa L d).card+j*pendiente L := by
  obtain ⟨D,v⟩ := fija L
  refine ⟨D,fun d l j=>?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    rw [←Nat.add_assoc d j 1,cantidad,v (d+j) (by omega),ih,Nat.succ_mul,Nat.add_assoc]
    all_goals rfl

theorem cero : pendiente L=0 ↔ ∀n,0<n → n≤L → ¬Libre n := by
  rw [pendiente,card_eq_zero,eq_empty_iff_forall_notMem]
  constructor
  · intro a n p l v
    obtain ⟨x,t,_⟩ := (detecta p l).mp v
    exact a x (finalista.mpr t)
  intro t n a
  have b := finalista.mp a
  exact t n (b 0).1 (b 0).2.1 (libre b)

theorem sin_fuga : (∃d,Completo L d) ↔ pendiente L=0 := by
  constructor
  · rintro ⟨d,h⟩
    apply cero.mpr
    exact fun n p l=>CodexBAvocetasElPasoAnteriorALaVuelta.repite (CodexBAvocetasLasDosPruebasConCualquierCierre.vuelve h n p l)
  intro a
  obtain ⟨D,v⟩ := fija L
  exact ⟨D,completo ((v D le_rfl).trans (card_eq_zero.mp a))⟩

end CodexBAvocetasLaPendienteEnteraDeCadaMapa
#print axioms CodexBAvocetasLaPendienteEnteraDeCadaMapa.inferior
#print axioms CodexBAvocetasLaPendienteEnteraDeCadaMapa.afin
#print axioms CodexBAvocetasLaPendienteEnteraDeCadaMapa.cero
#print axioms CodexBAvocetasLaPendienteEnteraDeCadaMapa.sin_fuga
