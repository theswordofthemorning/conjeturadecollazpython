import CodexBAvocetasElConteoHastaPesoDos

/- Codex B · R1083 · Avocetas. Que el recuento observado valga en todas las alturas equivale a descartar los pesos desde tres. A un tope dado el descarte se aplica también en alturas mayores al restringir los pesos. -/
namespace CodexBAvocetasElConteoEnCadaAltura
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBEncuentroDieciseis (continua)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas izq der)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasContraccion (positivo)
open CodexBAvocetasRecortarElIndice (suelo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma menor)
open CodexBAvocetasCopias (puntas amplia)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b d e i j k l m n p q r s t u v w x y z M : ℕ}
open CodexBAvocetasLasDosVisitasAlCorte (rama fin Salto Reparto Caso llega ordena)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasUmbral (crece)
open CodexBAvocetasElPesoDeUnaVisita (tramo inicial destino recorre total orden maximo)
open CodexBAvocetasUnPesoParaTodaLaZonaTemprana (Temprana Acotados umbral adelanta finito)
open CodexBAvocetasUnSoloVecinoImpar (divide_todo)
open CodexBAvocetasUnSoloPasoEntreLlegadas (coef)
open CodexBAvocetasElTerminoQueSobrevive (Sumas)
variable {W H K : ℕ}
open CodexBAvocetasElSaltoQuePagaUnImpar (paso cuatro interior salto)
open CodexBAvocetasElAdelantoDelSegundoPar (Visita extiende columnas)
open CodexBAvocetasCertificado (Cuatro)
open CodexBAvocetasRecortarLosCuatroRelojes (corta vuelve exacto)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad)
open CodexBAvocetasCincoNivelesDeMargen (ceros eleva)
open CodexBAvocetasLaFirmaDelSufijo (partes)
set_option maxHeartbeats 2600000
open CodexBAvocetasElCatalogoDelPlazoTemprano (igual)
open CodexBAvocetasLasVisitasDePesoUnoYDos (Opcion par)
open CodexBAvocetasSoloElRepartoCruzado (necesario)
open CodexBAvocetasCincoPasosDesdeVeinte (Veinte final basta desde)
open CodexBAvocetasLaDireccionDeUnSoloImpar (ecuacion forma)
open CodexBAvocetasTreceYCadaCuadrupleMasUno (raiz corto altura indice ley cuenta cabe da lista distinta)
open CodexBAvocetasLosDosPasosGanados (punto gana)
open CodexBAvocetasLosRelojesQueFaltan (inicial siguientes)
open CodexBAvocetasLaPrimeraFechaDeCadaRaiz (plazo plazo_altura minimo reparto)
open Finset
open CodexBAvocetasElConteoHastaPesoDos (cantidad cuenta_total)
open CodexBAvocetasUnaAlturaDecideCadaPesoTemprano (prueba Hay alguna)

def SinOtros (W : ℕ) := ∀ w, 2<w → w≤W → prueba w=false
def aciertos (d t : ℕ) :=
  (range (2^d)).filter fun i=>0 < i ∧ acierta t (numero 0 1 d i)=true

theorem excluye (s : SinOtros W) (h : 0 < i) (b : i<2^d) (v : peso d i≤W)
    (l : t≤d) (g : acierta t (numero 0 1 d i)=true) : peso d i≤2 := by
  by_contra! a
  have u := (alguna (peso d i)).mp ⟨d,i,h,b,rfl,adelanta g l⟩
  rw [s _ a v] at u
  contradiction

theorem formula (s : SinOtros W) (a : d≤W) (l : t≤d) :
    (aciertos d t).card=cantidad d t := by
  rw [←cuenta_total l]
  apply congrArg Finset.card
  ext i
  simp only [aciertos,CodexBAvocetasElConteoHastaPesoDos.columnas,mem_filter,mem_range]
  exact ⟨fun ⟨b,h,g⟩=>⟨b,h,excluye s h b ((pocos ..).trans a) l g,g⟩,
    fun ⟨b,h,_,g⟩=>⟨b,h,g⟩⟩

theorem necesario (g : ∀ d, (aciertos d d).card=d/2-2) (W : ℕ) : SinOtros W := by
  intro w v _
  by_contra e
  obtain ⟨d,i,h,b,t,u⟩ := (alguna w).mpr (Bool.eq_true_of_not_eq_false e)
  let c := CodexBAvocetasElConteoHastaPesoDos.columnas d d
  have a : c⊆aciertos d d := by
    intro j z
    simp only [c,CodexBAvocetasElConteoHastaPesoDos.columnas,aciertos,mem_filter,mem_range] at z ⊢
    exact ⟨z.1,z.2.1,z.2.2.2⟩
  have f : (aciertos d d).card=c.card := by
    rw [g,show c.card=cantidad d d from cuenta_total le_rfl];simp [cantidad]
  have p : i∈aciertos d d := mem_filter.mpr ⟨mem_range.mpr b,h,u⟩
  rw [←Finset.eq_of_subset_of_card_le a f.le] at p
  have k := (mem_filter.mp p).2.2.1
  omega

theorem criterio :
    (∀ d, (aciertos d d).card=d/2-2) ↔ ∀ W, SinOtros W := by
  refine ⟨necesario,fun g d=>?_⟩
  simpa [cantidad] using formula (g d) le_rfl le_rfl

end CodexBAvocetasElConteoEnCadaAltura
#print axioms CodexBAvocetasElConteoEnCadaAltura.excluye
#print axioms CodexBAvocetasElConteoEnCadaAltura.formula
#print axioms CodexBAvocetasElConteoEnCadaAltura.necesario
#print axioms CodexBAvocetasElConteoEnCadaAltura.criterio
