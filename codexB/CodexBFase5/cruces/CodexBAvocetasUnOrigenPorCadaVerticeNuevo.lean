import CodexBAvocetasElMapaAntesDelCorte

/- Codex B · R1444 · Avocetas. Cada valor añadido por un corte tiene un único primer origen. Los anteriores lo alcanzan sólo después del plazo. -/
namespace CodexBAvocetasUnOrigenPorCadaVerticeNuevo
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

theorem fuera (a : Nuevo L d n) : iterar d n∉mapa L d := by
  intro h
  obtain ⟨x,p,l,k,u,e⟩ := dentro h
  exact a.2.2.2 x p l k u e

theorem existe (p : 0<n) (l : n≤L) (z : iterar d n∉mapa L d) :
    ∃x,Nuevo L d x ∧ iterar d x=iterar d n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases v : Vence d n
    · refine ⟨n,⟨p,l,v,?_⟩,rfl⟩
      intro x b g k c e
      exact z (e ▸ esta b g c)
    unfold Vence at v
    push Not at v
    obtain ⟨k,u,x,e,w⟩ := v
    have r := positiva_x p ⟨d,k,u,e⟩
    rcases eq_or_lt_of_le u with t|t
    · subst k
      obtain ⟨y,f,h⟩ := ih x w r (w.le.trans l) (by rwa [e])
      exact ⟨y,f,h.trans e⟩
    exact False.elim (z (e ▸ esta r (w.le.trans l) t))

theorem uno (h : y∈mapa L (d+1) \ mapa L d) :
    ∃!n,Nuevo L d n ∧ iterar d n=y := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  obtain ⟨n,p,l,k,t,rfl⟩ := dentro a
  have g : d≤k := le_of_not_gt fun u=>b (esta p l u)
  have f : k=d := by omega
  subst k
  obtain ⟨x,v,e⟩ := existe p l b
  exact ⟨x,⟨v,e⟩,fun y r=>unico r.1 v (r.2.trans e.symm)⟩

end CodexBAvocetasUnOrigenPorCadaVerticeNuevo
#print axioms CodexBAvocetasUnOrigenPorCadaVerticeNuevo.fuera
#print axioms CodexBAvocetasUnOrigenPorCadaVerticeNuevo.existe
#print axioms CodexBAvocetasUnOrigenPorCadaVerticeNuevo.uno
