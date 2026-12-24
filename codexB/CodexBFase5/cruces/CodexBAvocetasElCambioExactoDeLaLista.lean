import CodexBAvocetasElRelevoDentroDeCadaClase

/- Codex B · R1454 · Avocetas. Cuando se amplía el intervalo en una unidad la lista se queda igual, cambia un representante por otro o incorpora una nueva clase. -/
namespace CodexBAvocetasElCambioExactoDeLaLista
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

theorem igual (b : L+1∉finales (L+1)) : finales (L+1)=finales L := by
  ext n
  constructor
  · intro a
    have l := (finalista.mp a 0).2.1
    exact conserva a (by
      have : n≠L+1 := fun e=>b (e ▸ a)
      omega)
  intro a
  by_contra v
  exact b (reemplaza a v).1

theorem agrega (b : L+1∈finales (L+1))
    (h : ∀n,n∈finales L → ¬Identicos (L+1) n) :
    finales (L+1)=insert (L+1) (finales L) := by
  ext n
  rw [mem_insert]
  constructor
  · intro a
    rcases eq_or_lt_of_le (finalista.mp a 0).2.1 with r|r
    · exact Or.inl r
    exact Or.inr (conserva a (by omega))
  rintro (rfl|a)
  · exact b
  by_contra t
  exact h n a (reemplaza a t).2

theorem cambia (b : L+1∈finales (L+1)) (a : n∈finales L) (e : Identicos (L+1) n) :
    finales (L+1)=insert (L+1) ((finales L).erase n) := by
  have u := CodexBAvocetasElRelevoDentroDeCadaClase.pierde a b e
  ext x
  rw [mem_insert,mem_erase]
  constructor
  · intro t
    rcases eq_or_lt_of_le (finalista.mp t 0).2.1 with r|r
    · exact Or.inl r
    exact Or.inr ⟨fun q=>u (q ▸ t),conserva t (by omega)⟩
  rintro (rfl|⟨q,t⟩)
  · exact b
  by_contra v
  have h := identicos_trans (identicos_symm (reemplaza t v).2) e
  exact q (distinto (finalista.mp t) (finalista.mp a) h)

end CodexBAvocetasElCambioExactoDeLaLista
#print axioms CodexBAvocetasElCambioExactoDeLaLista.igual
#print axioms CodexBAvocetasElCambioExactoDeLaLista.agrega
#print axioms CodexBAvocetasElCambioExactoDeLaLista.cambia
