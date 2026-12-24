import CodexBAvocetasElPrimerOrigenAlCorte

/- Codex B · R1458 · Avocetas. A fecha positiva cada origen estrena para un intervalo de extremos L. Su tope es el menor origen que se adelanta. -/
namespace CodexBAvocetasCadaOrigenCubreUnIntervaloDeExtremos
open Salidas (T iterar sumar)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence precede)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias (Alcanza misma_clase positiva_x)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo)
open IgualdadIdentitaria (Collatz)
open CodexBAvocetasLaRespuestaFinalDeTodasLasCopias (Fondo)
open CodexBAvocetasElMinimoEnteroDeLasLlegadas (minimo visita_min acota)
open CodexBAvocetasElSiguienteDeUnaClase (siguiente)
open CodexBAvocetasElSumandoDeLaColumna (ultimo)
open CodexBAvocetasUnIntervaloDeTresMediosSinGanadores (fin Franja Copia cubre agota)
open CodexBAvocetasQuienEstrenaUnVertice (Nuevo prefijo unico inicio)
open CodexBAvocetasElMapaAntesDelCorte (mapa esta dentro crece)
open CodexBAvocetasLosEstrenosCuentanElCrecimiento (activos miembro reduce cantidad)
open CodexBAvocetasCerrarSinPedirSocioMenor (Completo sin_activos completo criterio franja)
open CodexBAvocetasLasDosPruebasConCualquierCierre (copia)
open CodexBAvocetasElUltimoFondoEnElIntervalo (Siempre caracter)
open CodexBAvocetasLaListaFinalDeLosEstrenos (finales finalista queda fija)
open CodexBAvocetasLaPendienteEnteraDeCadaMapa (pendiente inferior afin cero sin_fuga)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElPrimerOrigenAlCorte (Llega menor llega cota propio gana desciende limite)

noncomputable def tope (d n : ℕ) := menor d (T n)

theorem cabe (d n : ℕ) : tope d n≤T n := propio d (T n)

theorem baja (l : j≤d) : tope d n≤tope j n := desciende l

theorem sucesor (n : ℕ) : ∃D,∀d≥D,tope d n=siguiente n := limite (T n)

theorem tramo (L d n : ℕ) :
    Nuevo L (d+1) n ↔ 0<n ∧ n≤L ∧ Vence (d+1) n ∧ L<tope d n := by
  constructor
  · rintro ⟨p,b,v,u⟩
    refine ⟨p,b,v,?_⟩
    obtain ⟨k,l,e⟩ := llega d (T n)
    have t : iterar k (menor d (T n))=iterar (d+1) n := by rw [iterar];exact e
    have a := positiva_x p ⟨d+1,k,by omega,t⟩
    exact lt_of_not_ge fun h=>u _ a h k (by omega) t
  rintro ⟨p,b,v,u⟩
  refine ⟨p,b,v,?_⟩
  intro x _ r k l e
  have t : iterar k x=iterar d (T n) := by rw [iterar] at e;exact e
  exact u.not_ge ((cota ⟨k,by omega,t⟩).trans r)

theorem acorta (a : Nuevo L (d+1) n) (b : n≤K) (c : K≤L) : Nuevo K (d+1) n := by
  obtain ⟨p,_,v,t⟩ := (tramo ..).mp a
  exact (tramo ..).mpr ⟨p,b,v,c.trans_lt t⟩

end CodexBAvocetasCadaOrigenCubreUnIntervaloDeExtremos
#print axioms CodexBAvocetasCadaOrigenCubreUnIntervaloDeExtremos.cabe
#print axioms CodexBAvocetasCadaOrigenCubreUnIntervaloDeExtremos.baja
#print axioms CodexBAvocetasCadaOrigenCubreUnIntervaloDeExtremos.sucesor
#print axioms CodexBAvocetasCadaOrigenCubreUnIntervaloDeExtremos.tramo
#print axioms CodexBAvocetasCadaOrigenCubreUnIntervaloDeExtremos.acorta
