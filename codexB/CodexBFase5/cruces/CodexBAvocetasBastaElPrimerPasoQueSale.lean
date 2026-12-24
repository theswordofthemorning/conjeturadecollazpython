import CodexBAvocetasLaUnionExactaDeLosIntervalos

/- Codex B · R1460 · Avocetas. Un mapa cierra en el corte siguiente si y sólo si el menor origen al corte para cada imagen inmediata ya está en el intervalo. -/
namespace CodexBAvocetasBastaElPrimerPasoQueSale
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
open CodexBAvocetasLaUnionExactaDeLosIntervalos (hueco)

theorem todos (L d : ℕ) :
    Completo L (d+1) ↔ ∀n,0<n → n≤L → tope d n≤L := by
  constructor
  · intro h n p l
    obtain ⟨x,_,b,k,u,e⟩ := dentro (h n p l (d+1))
    rw [iterar] at e
    exact (cota ⟨k,by omega,e⟩).trans b
  intro t
  exact (hueco ..).mpr (fun n p l _=>t n p l)

def Sale (L y : ℕ) := L<y ∧ y≤fin L ∧ y%3=2

theorem impar (p : 0<n) (l : n≤L) (h : L<T n) : Sale L (T n) := by
  unfold Sale
  have v := CodexBAvocetasElRecintoDeUnaFranja.bajo l
  refine ⟨h,v,?_⟩
  rw [T] at h ⊢
  split at h <;> split <;> omega

theorem sale (t : Sale L y) : ∃n,0<n ∧ n≤L ∧ n%2=1 ∧ T n=y := by
  unfold Sale fin at t
  refine ⟨(2*y-1)/3,by omega,by omega,by omega,?_⟩
  rw [T]
  split <;> omega

theorem pocos (L d : ℕ) :
    Completo L (d+1) ↔ ∀y,Sale L y → menor d y≤L := by
  rw [todos]
  constructor
  · intro h y t
    obtain ⟨n,p,l,_,rfl⟩ := sale t
    exact h n p l
  intro h n p l
  rcases le_or_gt (T n) L with r|r
  · exact (cabe d n).trans r
  exact h _ (impar p l r)

end CodexBAvocetasBastaElPrimerPasoQueSale
#print axioms CodexBAvocetasBastaElPrimerPasoQueSale.todos
#print axioms CodexBAvocetasBastaElPrimerPasoQueSale.impar
#print axioms CodexBAvocetasBastaElPrimerPasoQueSale.sale
#print axioms CodexBAvocetasBastaElPrimerPasoQueSale.pocos
