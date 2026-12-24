import CodexBAvocetasElSucesorDeRestoDos

/- Codex B · R1464 · Avocetas. Si el menor origen que se adelanta tiene resto dos y la base gana, el tope es exactamente la imagen inmediata. -/
namespace CodexBAvocetasElTopeDeRestoDos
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
open CodexBAvocetasCadaOrigenCubreUnIntervaloDeExtremos (tope cabe baja sucesor tramo acorta)
open CodexBAvocetasBastaElPrimerPasoQueSale (Sale todos pocos)
open CodexBAvocetasLosGanadoresDeLaSalida (mejor retrocede alta origen sigue)
open CodexBAvocetasLosDosPredecesoresDeUnaVisita (retro inversa alcanza)

theorem tope_dos (h : Vence (d+1) n) (q : n%2=1) :
    tope d n%3=2 ↔ tope d n=T n := by
  constructor
  · intro r
    let y := tope d n
    have v : T (2*y/3)=y := (inversa ..).mpr (Or.inr ⟨r,rfl⟩)
    obtain ⟨k,u,e⟩ := llega d (T n)
    have b : n≤2*y/3 := h (k+1) (by omega) _ (by rw [iterar,v,iterar];exact e)
    have c : y≤T n := cabe ..
    change y=T n
    change y%3=2 at r
    rw [T] at c ⊢
    split at c <;> split <;> omega
  intro e
  rw [e,T]
  split <;> omega

theorem reconocible (h : Vence (d+1) n) (q : n%2=1) :
    tope d n%3=2 ↔ Vence d (T n) := (tope_dos h q).trans (gana d (T n)).symm

theorem cubre (h : Vence (d+1) n) (p : 0<n) (q : n%2=1) (t : tope d n%3=2)
    (l : n≤L) (a : L<T n) : Nuevo L (d+1) n :=
  alta p q l a ((reconocible h q).mp t)

end CodexBAvocetasElTopeDeRestoDos
#print axioms CodexBAvocetasElTopeDeRestoDos.tope_dos
#print axioms CodexBAvocetasElTopeDeRestoDos.reconocible
#print axioms CodexBAvocetasElTopeDeRestoDos.cubre
