import CodexBElPrecioExactoDeTodasLasUves
import CodexBEntradaPorCapa

/- Codex B · R444. Entre viajeros de los 6800 padres nunca se pierde un vértice. Cada vecino aporta uno nuevo porque ningún origen admite dos preimágenes. -/
namespace CodexBCadaVecinoAportaUnaUveDistinta
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBCopiasEnProgresion (positivo)
open CodexBDosBloquesDeParidad (Iguales criterio)
open IgualdadIdentitaria (Identicos LlegaA1 Collatz llega_a_1_iff)
open CodexBUnDigitoEnTresFechas (tinta Lee Admite Siempre separa parte)
open CodexBLaEntradaPorElCuatro (Entrada)
open CodexBNumeradorDeLaPrimeraEntrada (extremo num)
open CodexBLosTritosLeenHaciaAtras (ultima atras prefijo sufijo)
open CodexBLaIgualdadIdentitariaSinHipotesis (cruce)
open CodexBElRelojDeDosViajeros (PrimeraV centro)
open CodexBElDenominadorExactoDeUnaUve (certificado)
open CodexBCuantosPasosSeCancelan (recta tritos misma cancela cola)
open CodexBUnaCoordenadaParaTodasLasUves (clave junta equivale misma_capa uve ramas cambio_escala)
open CodexBElArbolDeLosNumeradores (etiqueta numeradores trunca retrocede)
open CodexBTriangulacionPorCapas (ultimo juntos bifurca paso_atras triangula)
open CodexBLaPrimeraUveEntreTodosLosDesfases (Comun lleva alinea minima acorta corte)
open CodexBOrdenPorTritosDesdeLaRaiz (camino Orden Comparte entre pega vecinos)
open CodexBTodasLasParejasPorLosVecinos (cadena par)
open CodexBElMinimoEntreDosRamas (Lista Cota)
open CodexBLasUvesAntesDeTodaVuelta (SinVuelta previas libre desfase_unico)
open CodexBArbolDeUnVerticeCualquiera (Arbol vista vertice al_dos vecino solo_vecinos)
open CodexBCuantosVerticesTieneElMapa (vertices son maximo ambos fecha unica_altura)
open CodexBArbolDeUnVerticeCualquiera (capa)
open Finset
open CodexBLaUnicaRepeticionDeUnVertice (despues separadas baja inicia semilla)
open CodexBElPrecioExactoDeTodasLasUves (Unicas origenes cruces dobles propio cuenta_cruces)
open CodexBEncuentroDieciseis (viajero)
open CodexBEntradaPorCapa (resto)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2450000

variable {X D U : ℕ → ℕ}

theorem dos (e : T x=T y) (u : x≠y) : T x%3=2 := by
  unfold T at *
  split_ifs at * <;> omega

theorem bifurcacion (g : Arbol z H N X D U) (t : w∈cruces N X D U) :
    w%3=2 := by
  obtain ⟨i,l,rfl⟩ := mem_image.mp t
  obtain ⟨b,e⟩ := mem_filter.mp l
  have a := mem_range.mp b
  obtain ⟨p,q,r⟩ := ambos g a
  have h := p.lt_of_ne e
  have u := despues g (by omega : i < i+1) a h q r
  have v := separadas g (by omega : i < i+1) a h u rfl
  have y := dos (show T (vista X D i (U i+1))=T (vista X D (i+1) (U i+1)) by
    rw [baja h,baja u];exact r) v
  rw [baja h] at y
  exact y

theorem semilla (p : ∀ i≤N, viajero (X i)) (t : w∈origenes N X D U) :
    viajero w := by
  obtain ⟨i,l,rfl⟩ := mem_image.mp t
  obtain ⟨b,e⟩ := mem_filter.mp l
  rw [propio e]
  exact p i (mem_range.mp b).le

theorem vacio (g : Arbol z H N X D U) (p : ∀ i≤N, viajero (X i)) :
    dobles N X D U=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro w h
  obtain ⟨a,b⟩ := mem_inter.mp h
  exact resto (semilla p a) (bifurcacion g b)

theorem exacto (g : Arbol z H N X D U) (p : ∀ i≤N, viajero (X i))
    (v : Unicas N X) : #(vertices N X D U)=N := by
  have h := CodexBElPrecioExactoDeTodasLasUves.cuenta g v
  rwa [vacio g p,card_empty,add_zero] at h

theorem inyectiva (g : Arbol z H N X D U) (p : ∀ i≤N, viajero (X i))
    (v : Unicas N X) : Set.InjOn (vertice X D U) (Set.Iio N) := by
  have r := exacto g p v
  unfold vertices at r
  have k := card_image_iff.mp (r.trans (card_range N).symm)
  exact fun _ h _ t e=>k (mem_range.mpr h) (mem_range.mpr t) e

end CodexBCadaVecinoAportaUnaUveDistinta
#print axioms CodexBCadaVecinoAportaUnaUveDistinta.dos
#print axioms CodexBCadaVecinoAportaUnaUveDistinta.bifurcacion
#print axioms CodexBCadaVecinoAportaUnaUveDistinta.semilla
#print axioms CodexBCadaVecinoAportaUnaUveDistinta.vacio
#print axioms CodexBCadaVecinoAportaUnaUveDistinta.exacto
#print axioms CodexBCadaVecinoAportaUnaUveDistinta.inyectiva
