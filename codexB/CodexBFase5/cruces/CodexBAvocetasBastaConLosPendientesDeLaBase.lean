import CodexBAvocetasElTestDeUnaVueltaComun

/- Codex B · R1440 · Avocetas. Al cubrir la franja basta decidir las bases que aún ganan. Un plazo de repetición sólo para ellas permite probar el intervalo con una copia. -/
namespace CodexBAvocetasBastaConLosPendientesDeLaBase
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
open CodexBAvocetasElTestDeUnaVueltaComun (si_pierden bases una)

def Pendientes (M d n : ℕ) := 1<n ∧ n≤M ∧ Vence d n

theorem resuelve (h : Franja M d)
    (t : ∀n,Pendientes M d n → ∃j,¬Vence j n) : Intervalo (fin M+1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p l
    by_cases u : n=1
    · exact (llega_a_1_iff _).mpr (by rw [u];exact identicos_refl 1)
    by_contra g
    have z := necesaria p g (fun y c e=>ih y c e (c.trans l))
    rcases le_or_gt n M with r|r
    · obtain ⟨j,v⟩ := t n ⟨by omega,r,z d⟩
      exact v (z _)
    exact h n r (by omega) (z d)

theorem test (h : Franja M d)
    (t : ∀n,Pendientes M d n → Repite N n)
    (c : ∀n,Pendientes M d n → Vence N n → Vence N (n+2^N)) :
    Intervalo (fin M+1) := by
  apply resuelve h
  intro n a
  have l := a.1
  exact ⟨N,fun v=>altas (by omega : 0<n) (t n a)
    (by decide : 0<1) (by simpa using c n a v)⟩

theorem directa (h : Franja M d) (t : Hasta (fin M) N) :
    Intervalo (fin M+1) ↔ Copia M N :=
  ⟨fun a n p l=>(una t le_rfl).mp a n p (l.trans (cubre M)),
    fun c=>test h (fun n a=>t n (lt_trans (by decide) a.1) (a.2.1.trans (cubre M)))
      (fun n a=>c n a.1 a.2.1)⟩

end CodexBAvocetasBastaConLosPendientesDeLaBase
#print axioms CodexBAvocetasBastaConLosPendientesDeLaBase.resuelve
#print axioms CodexBAvocetasBastaConLosPendientesDeLaBase.test
#print axioms CodexBAvocetasBastaConLosPendientesDeLaBase.directa
