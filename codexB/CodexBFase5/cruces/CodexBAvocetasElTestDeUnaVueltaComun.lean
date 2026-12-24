import CodexBAvocetasLaBaseYLasCopiasEnUnaSolaVuelta

/- Codex B · R1439 · Avocetas. Un plazo común de repetición para los primeros L reduce la llegada al uno a las bases que ganan en el paso anterior. -/
namespace CodexBAvocetasElTestDeUnaVueltaComun
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence precede)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias (Alcanza misma_clase positiva_x)
open CodexBAvocetasUnaRepeticionDescartaLaRama (vuelta)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo visita)
open IgualdadIdentitaria (Identicos identicos_refl identicos_symm identicos_trans LlegaA1 llega_a_1_iff Collatz)
open CodexBIdentidad (shortcut)
open CodexBAvocetasLaRespuestaFinalDeTodasLasCopias (Fondo)
open CodexBAvocetasElMinimoEnteroDeLasLlegadas (fuerza)
open CodexBAvocetasLaExcepcionQueNoSeVa (Excepcion persiste ciclica)
open CodexBAvocetasElSumandoDeLaColumna (ultimo)
open CodexBAvocetasCuandoElRecordBastaParaElIntervalo (necesaria)
open CodexBAvocetasUnIntervaloDeTresMediosSinGanadores (fin Franja Copia cubre agota)
open CodexBAvocetasElRecintoDeUnaFranja (recinto cantidad bajo visita_corta)
open CodexBAvocetasLaUltimaFechaNoAnadeVertices (todas_dentro)
open CodexBAvocetasElPlazoDelRecintoFinito (pareja_fecha recorta)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLasCopiasPierdenEnLaPrimeraVuelta (Repite altas)
open CodexBAvocetasDespuesDeLaRepeticionSeVuelveAlPlazo (breve en_plazo)
open CodexBAvocetasUnOrigenPermanentePorCuencaCiclica (cuenca caracter)
open CodexBAvocetasElPasoAnteriorALaVuelta (repite Hasta plazo)
open CodexBAvocetasLaBaseYLasCopiasEnUnaSolaVuelta (base cuenta extiende juntas identifica)

theorem si_pierden (a : ∀n,1<n → n≤L → ¬Vence d n) :
    Intervalo (L+1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p l
    by_cases u : n=1
    · exact (llega_a_1_iff _).mpr (by rw [u];exact identicos_refl 1)
    by_contra g
    exact a n (by omega) (by omega) (necesaria p g (fun y c e=>ih y c e (c.trans l)) d)

theorem bases (t : Hasta L N) (u : N≤d+1) :
    Intervalo (L+1) ↔ ∀n,1<n → n≤L → ¬Vence d n :=
  ⟨fun a n p l v=>fuerza p ((base t (by omega : 0<n) l u).mp v)
    (a n (by omega) (by omega)),si_pierden⟩

theorem una (t : Hasta L N) (u : N≤d) :
    Intervalo (L+1) ↔ Copia L d := by
  rw [bases t (by omega : N≤d+1)]
  refine ⟨fun a n p l v=>False.elim (a n p l v),fun a n p l v=>?_⟩
  have g := (juntas t (by omega : 0<n) l u).2 1 (by decide)
  exact g (by simpa using a _ p l v)

end CodexBAvocetasElTestDeUnaVueltaComun
#print axioms CodexBAvocetasElTestDeUnaVueltaComun.si_pierden
#print axioms CodexBAvocetasElTestDeUnaVueltaComun.bases
#print axioms CodexBAvocetasElTestDeUnaVueltaComun.una
