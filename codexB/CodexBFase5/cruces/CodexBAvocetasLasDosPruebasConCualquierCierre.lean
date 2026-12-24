import CodexBAvocetasCerrarSinPedirSocioMenor

/- Codex B · R1447 · Avocetas. Un mapa completo a cualquier fecha permite decidir el intervalo y sustituir la franja por la ausencia de estrenos. -/
namespace CodexBAvocetasLasDosPruebasConCualquierCierre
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

theorem vuelve (h : Completo L d) : Hasta L (mapa L d).card := cerrado h le_rfl

theorem base (h : Completo L d) :
    Intervalo (L+1) ↔ ∀n,1<n → n≤L → ¬Vence ((mapa L d).card-1) n :=
  bases (vuelve h) (by omega)

theorem copia (h : Completo L d) :
    Intervalo (L+1) ↔ Copia L (mapa L d).card := una (vuelve h) le_rfl

theorem global :
    Collatz ↔ ∀R,∃L≥R,∃d, activos L d=∅ ∧ Copia L (mapa L d).card := by
  constructor
  · intro t R
    obtain ⟨D,v⟩ := agota t (fin (R+1))
    have h : Franja (R+1) (D+1) :=
      fun n p l=>v (D+1) (by omega) n l (by omega)
    have a := franja (by omega) h
    exact ⟨_,(Nat.le_succ _).trans (cubre (R+1)),_,sin_activos a,
      (copia a).mp (fun n p _=>t n p)⟩
  intro t n p
  obtain ⟨L,l,d,a,h⟩ := t n
  exact (copia (completo a)).mpr h n p (Nat.lt_succ_of_le l)

end CodexBAvocetasLasDosPruebasConCualquierCierre
#print axioms CodexBAvocetasLasDosPruebasConCualquierCierre.vuelve
#print axioms CodexBAvocetasLasDosPruebasConCualquierCierre.base
#print axioms CodexBAvocetasLasDosPruebasConCualquierCierre.copia
#print axioms CodexBAvocetasLasDosPruebasConCualquierCierre.global
