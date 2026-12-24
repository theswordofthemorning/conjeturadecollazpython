import CodexBAvocetasDespuesDeLaRepeticionSeVuelveAlPlazo

/- Codex B · R1437 · Avocetas. Si ambas trayectorias se repiten hasta N y se tocan, una llega a cada destino de la otra desde N menos uno en como máximo N menos uno pasos. -/
namespace CodexBAvocetasElPasoAnteriorALaVuelta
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

theorem repite (a : Repite N n) : ¬Libre n := by
  obtain ⟨i,j,l,_,e⟩ := a
  exact fun r=>l.ne (r e)

theorem anterior (a : Repite N n) (b : Repite N x) (h : Identicos x n) (u : N≤d+1) :
    ∃k<N,iterar k x=iterar d n := by
  obtain ⟨k,t,e⟩ := (shortcut ..).mp h
  obtain ⟨r,l,f⟩ := breve a t
  have v : r≤d := by omega
  obtain ⟨i,c,g⟩ := breve b (k+(d-r))
  refine ⟨i,c,?_⟩
  rw [g,sumar,e,←f,←sumar,Nat.add_sub_of_le v]

def Hasta (L N : ℕ) := ∀n,0<n → n≤L → Repite N n

theorem plazo (t : Hasta L N) (p : 0<n) (l : n≤L) (u : N≤d+1) :
    Vence d n ↔ ∀x, Identicos x n → n≤x := by
  refine ⟨?_,fun a k v x e=>a x (misma_clase ⟨_,_,v,e⟩)⟩
  intro a x h
  by_contra! z
  have r := t n p l
  have q := positiva_x p (cuenca (repite r) h)
  obtain ⟨k,c,e⟩ := anterior r (t x q (z.le.trans l)) h u
  exact z.not_ge (a k (by omega) x e)

end CodexBAvocetasElPasoAnteriorALaVuelta
#print axioms CodexBAvocetasElPasoAnteriorALaVuelta.repite
#print axioms CodexBAvocetasElPasoAnteriorALaVuelta.anterior
#print axioms CodexBAvocetasElPasoAnteriorALaVuelta.plazo
