import CodexBAvocetasBastaConLosPendientesDeLaBase

/- Codex B · R1441 · Avocetas. En un recinto cerrado basta el cardinal para las copias y el paso anterior para las bases. -/
namespace CodexBAvocetasElCardinalYaBasta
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
open CodexBAvocetasBastaConLosPendientesDeLaBase (directa)

theorem cerrado {S : Finset ℕ} (h : ∀n,0<n → n≤L → ∀j,iterar j n∈S) (b : S.card≤N) :
    Hasta L N := fun n p l=>pareja_fecha (h n p l) b

theorem recinto_repite (a : 0<d) (h : Franja M d) (b : (recinto M d).card≤N) :
    Hasta (fin M) N := cerrado (fun _ p l=>todas_dentro a h p l) b

theorem cardinal (a : 0<d) (h : Franja M d) :
    Intervalo (fin M+1) ↔ Copia M (recinto M d).card :=
  directa h (recinto_repite a h le_rfl)

theorem previo (a : 0<d) (h : Franja M d) :
    Intervalo (fin M+1) ↔ ∀n,1<n → n≤fin M → ¬Vence ((recinto M d).card-1) n :=
  bases (recinto_repite a h le_rfl) (by omega)

theorem global :
    Collatz ↔ ∀R, ∃M≥R, ∃d>0, Franja M d ∧ Copia M (recinto M d).card := by
  constructor
  · intro h R
    obtain ⟨D,t⟩ := agota h (fin (R+1))
    have v : Franja (R+1) (D+1) :=
      fun n p l=>t (D+1) (by omega) n l (by omega)
    exact ⟨R+1,by omega,D+1,by omega,v,(cardinal (by omega) v).mp (fun n p _=>h n p)⟩
  intro h n p
  obtain ⟨M,l,d,a,v,t⟩ := h n
  exact (cardinal a v).mpr t n p (Nat.lt_succ_of_le (l.trans (cubre M)))

end CodexBAvocetasElCardinalYaBasta
#print axioms CodexBAvocetasElCardinalYaBasta.cerrado
#print axioms CodexBAvocetasElCardinalYaBasta.recinto_repite
#print axioms CodexBAvocetasElCardinalYaBasta.cardinal
#print axioms CodexBAvocetasElCardinalYaBasta.previo
#print axioms CodexBAvocetasElCardinalYaBasta.global
