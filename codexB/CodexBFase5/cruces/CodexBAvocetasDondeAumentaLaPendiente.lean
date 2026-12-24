import CodexBAvocetasElCambioExactoDeLaLista

/- Codex B · R1455 · Avocetas. La pendiente crece en una unidad precisamente al entrar el mínimo de una clase de fuga. -/
namespace CodexBAvocetasDondeAumentaLaPendiente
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

def Primera (n : ℕ) := Libre n ∧ ∀x,0<x → Identicos x n → n≤x

theorem primera (L : ℕ) :
    Primera (L+1) ↔ L+1∈finales (L+1) ∧ ∀n,n∈finales L → ¬Identicos (L+1) n := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨(entra _).mpr ⟨?_,a⟩,?_⟩
    · apply (CodexBAvocetasElMinimoEnteroDeLasLlegadas.caracteriza _).mpr
      exact fun x h=>b x (positiva_x (Nat.succ_pos _) h) (misma_clase h)
    intro n h e
    have u := finalista.mp h 0
    have v := b n u.1 (identicos_symm e)
    have t := u.2.1
    omega
  rintro ⟨a,b⟩
  have v := libre (finalista.mp a)
  refine ⟨v,?_⟩
  intro x p e
  by_contra! t
  have r : Libre x := by
    by_contra h
    exact otra h (identicos_symm e) v
  obtain ⟨n,c,g⟩ := (detecta p (by omega : x≤L)).mp r
  exact b n (finalista.mpr c) (identicos_symm (identicos_trans g e))

theorem fuera (L : ℕ) : L+1∉finales L := by
  intro t
  have a := (finalista.mp t 0).2.1
  omega

theorem aumenta (a : Primera (L+1)) : pendiente (L+1)=pendiente L+1 := by
  obtain ⟨b,h⟩ := (primera _).mp a
  exact congrArg card (agrega b h) |>.trans (card_insert_of_notMem (fuera L))

theorem conserva (a : ¬Primera (L+1)) : pendiente (L+1)=pendiente L := by
  by_cases b : L+1∈finales (L+1)
  · have z : ¬∀n,n∈finales L → ¬Identicos (L+1) n :=
      fun h=>a ((primera L).mpr ⟨b,h⟩)
    push Not at z
    obtain ⟨n,t,e⟩ := z
    have v : L+1∉(finales L).erase n := fun h=>fuera _ (mem_erase.mp h).2
    rw [pendiente,pendiente,cambia b t e,card_insert_of_notMem v]
    exact card_erase_add_one t
  exact congrArg card (igual b)

end CodexBAvocetasDondeAumentaLaPendiente
#print axioms CodexBAvocetasDondeAumentaLaPendiente.primera
#print axioms CodexBAvocetasDondeAumentaLaPendiente.fuera
#print axioms CodexBAvocetasDondeAumentaLaPendiente.aumenta
#print axioms CodexBAvocetasDondeAumentaLaPendiente.conserva
