import CodexBAvocetasLaPendienteEnteraDeCadaMapa

/- Codex B · R1452 · Avocetas. Un crecimiento menor que j en cualquier ventana de j pasos certifica la ausencia de fuga. La primera fecha sin estrenos queda dentro de la ventana o antes. -/
namespace CodexBAvocetasUnSoloEnsayoPorDebajoDeUnaRecta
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

theorem minimo (v : (activos L (d+j)).Nonempty) :
    (mapa L d).card+(j+1)≤(mapa L (d+j+1)).card := by
  induction j with
  | zero =>
    rw [add_zero,cantidad]
    exact Nat.add_le_add_left (show 1≤(activos L d).card from card_pos.mpr v) _
  | succ j ih =>
    have a := ih (v.mono (reduce (by omega)))
    rw [←Nat.add_assoc d j 1] at v ⊢
    rw [cantidad L (d+j+1),←Nat.add_assoc (mapa L d).card (j+1) 1]
    exact Nat.add_le_add a (show 1≤(activos L (d+j+1)).card from card_pos.mpr v)

theorem sella (t : (mapa L (d+j+1)).card<(mapa L d).card+(j+1)) :
    Completo L (d+j) := by
  apply completo
  by_contra h
  exact t.not_ge (minimo (nonempty_iff_ne_empty.mpr h))

theorem exacto (L : ℕ) :
    (∀n,0<n → n≤L → ¬Libre n) ↔
    ∃d j,(mapa L (d+j+1)).card<(mapa L d).card+(j+1) := by
  rw [←cero,←sin_fuga]
  constructor
  · rintro ⟨d,h⟩
    exact ⟨d,0,by rw [add_zero,cantidad,sin_activos h,card_empty,add_zero];omega⟩
  exact fun ⟨_,_,a⟩=>⟨_,sella a⟩

end CodexBAvocetasUnSoloEnsayoPorDebajoDeUnaRecta
#print axioms CodexBAvocetasUnSoloEnsayoPorDebajoDeUnaRecta.minimo
#print axioms CodexBAvocetasUnSoloEnsayoPorDebajoDeUnaRecta.sella
#print axioms CodexBAvocetasUnSoloEnsayoPorDebajoDeUnaRecta.exacto
