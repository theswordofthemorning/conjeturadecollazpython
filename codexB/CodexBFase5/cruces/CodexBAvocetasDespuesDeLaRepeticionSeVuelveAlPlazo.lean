import CodexBAvocetasLasCopiasPierdenEnLaPrimeraVuelta

/- Codex B · R1436 · Avocetas. Con una vuelta previa al plazo N toda visita se alcanza antes de N y desde ella se puede regresar al valor de fecha N. -/
namespace CodexBAvocetasDespuesDeLaRepeticionSeVuelveAlPlazo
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
open CodexBAvocetasLasCopiasPierdenEnLaPrimeraVuelta (Repite)

theorem breve (a : Repite N n) (t : ℕ) :
    ∃k<N, iterar k n=iterar t n := by
  obtain ⟨i,j,l,u,e⟩ := a
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases lt_or_ge t N with p|p
    · exact ⟨t,p,rfl⟩
    obtain ⟨k,r,f⟩ := ih (i+(t-j)) (by omega)
    exact ⟨k,r,f.trans (recorta e (u.trans p)).symm⟩

theorem retorna (a : Repite N n) (t : ℕ) :
    ∃s,iterar s (iterar t n)=iterar N n := by
  obtain ⟨k,u,e⟩ := breve a t
  exact ⟨N-k,by rw [←e,←sumar,Nat.add_sub_of_le u.le]⟩

theorem visita_final (a : Repite N n) (h : Identicos x n) :
    ∃s,iterar s x=iterar N n := by
  obtain ⟨k,t,e⟩ := (shortcut ..).mp h
  obtain ⟨s,g⟩ := retorna a t
  exact ⟨k+s,by rw [sumar,e,g]⟩

theorem en_plazo (a : Repite N n) (b : Repite N x) (h : Identicos x n) :
    ∃i<N,iterar i x=iterar N n := by
  obtain ⟨s,e⟩ := visita_final a h
  obtain ⟨i,l,f⟩ := breve b s
  exact ⟨i,l,f.trans e⟩

end CodexBAvocetasDespuesDeLaRepeticionSeVuelveAlPlazo
#print axioms CodexBAvocetasDespuesDeLaRepeticionSeVuelveAlPlazo.breve
#print axioms CodexBAvocetasDespuesDeLaRepeticionSeVuelveAlPlazo.retorna
#print axioms CodexBAvocetasDespuesDeLaRepeticionSeVuelveAlPlazo.visita_final
#print axioms CodexBAvocetasDespuesDeLaRepeticionSeVuelveAlPlazo.en_plazo
