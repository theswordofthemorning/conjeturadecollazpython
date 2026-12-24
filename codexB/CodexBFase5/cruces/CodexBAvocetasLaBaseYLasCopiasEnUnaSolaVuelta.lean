import CodexBAvocetasElPasoAnteriorALaVuelta

/- Codex B · R1438 · Avocetas. El último corte antes de la vuelta común ya clasifica todas las bases. En la vuelta se estabilizan también todas las copias. -/
namespace CodexBAvocetasLaBaseYLasCopiasEnUnaSolaVuelta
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

theorem base (t : Hasta L N) (p : 0<n) (l : n≤L) (u : N≤d+1) :
    Vence d n ↔ Fondo n :=
  (plazo t p l u).trans (caracter (repite (t n p l))).symm

theorem cuenta (t : Hasta L N) (p : 0<n) (l : n≤L) (u : N≤d+1) :
    Vence d n ↔ Excepcion n :=
  (base t p l u).trans (ciclica p (repite (t n p l))).symm

theorem extiende (a : Repite N n) (u : N≤d) : Repite d n := by
  obtain ⟨i,j,h,l,e⟩ := a
  exact ⟨i,j,h,l.trans u,e⟩

theorem juntas (t : Hasta L N) (p : 0<n) (l : n≤L) (u : N≤d) :
    (Vence d n ↔ Excepcion n) ∧ ∀b>0, ¬Vence d (n+2^d*b) :=
  ⟨cuenta t p l (by omega),fun _ v=>altas p (extiende (t n p l) u) v⟩

theorem identifica (t : Hasta L N) (p : 0<n) (l : n≤L) :
    Excepcion n ↔ Vence N n ∧ ¬Vence N (n+2^N) := by
  obtain ⟨e,b⟩ := juntas t p l le_rfl
  exact ⟨fun h=>⟨e.mpr h,by simpa using b 1 (by decide)⟩,fun h=>e.mp h.1⟩

end CodexBAvocetasLaBaseYLasCopiasEnUnaSolaVuelta
#print axioms CodexBAvocetasLaBaseYLasCopiasEnUnaSolaVuelta.base
#print axioms CodexBAvocetasLaBaseYLasCopiasEnUnaSolaVuelta.cuenta
#print axioms CodexBAvocetasLaBaseYLasCopiasEnUnaSolaVuelta.extiende
#print axioms CodexBAvocetasLaBaseYLasCopiasEnUnaSolaVuelta.juntas
#print axioms CodexBAvocetasLaBaseYLasCopiasEnUnaSolaVuelta.identifica
