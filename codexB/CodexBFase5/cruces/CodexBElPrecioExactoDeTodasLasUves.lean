import CodexBLaUnicaRepeticionDeUnVertice

/- Codex B · R443. Con semillas distintas cada vértice aporta uno o dos enlaces. El número de vértices más el de los dobles es el número de vecinos. -/
namespace CodexBElPrecioExactoDeTodasLasUves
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2450000

variable {X D U : ℕ → ℕ}

def Unicas (N : ℕ) (X : ℕ → ℕ) := ∀ i j, i≤N → j≤N → X i=X j → i=j

def origenes (N : ℕ) (X D U : ℕ → ℕ) :=
  ((range N).filter (fun i=>U i=D i)).image (vertice X D U)
def cruces (N : ℕ) (X D U : ℕ → ℕ) :=
  ((range N).filter (fun i=>¬U i=D i)).image (vertice X D U)
def dobles (N : ℕ) (X D U : ℕ → ℕ) := origenes N X D U ∩ cruces N X D U

theorem propio (h : U i=D i) (X : ℕ → ℕ) : vertice X D U i=X i := by
  rw [vertice,vista,h,Nat.sub_self,iterar]

theorem cuenta_origen (p : Unicas N X) (D U : ℕ → ℕ) :
    #(origenes N X D U)=#((range N).filter (fun i=>U i=D i)) := by
  apply card_image_of_injOn
  intro i u j v e
  obtain ⟨l,t⟩ := mem_filter.mp u
  obtain ⟨b,q⟩ := mem_filter.mp v
  rw [propio t,propio q] at e
  exact p _ _ (mem_range.mp l).le (mem_range.mp b).le e

theorem cuenta_cruces (g : Arbol z H N X D U) :
    #(cruces N X D U)=#((range N).filter (fun i=>¬U i=D i)) := by
  apply card_image_of_injOn
  intro i u j v e
  obtain ⟨l,t⟩ := mem_filter.mp u
  obtain ⟨b,q⟩ := mem_filter.mp v
  rcases lt_trichotomy i j with a|a|a
  · exact (t (inicia g a (mem_range.mp b) e)).elim
  · exact a
  exact (q (inicia g a (mem_range.mp l) e.symm)).elim

theorem union (X D U : ℕ → ℕ) (N : ℕ) :
    origenes N X D U ∪ cruces N X D U=vertices N X D U := by
  unfold origenes cruces vertices
  rw [←image_union,filter_union_filter_not_eq (fun i=>U i=D i)]

theorem cuenta (g : Arbol z H N X D U) (p : Unicas N X) :
    #(vertices N X D U)+#(dobles N X D U)=N := by
  unfold dobles
  rw [←union,card_union_add_card_inter,cuenta_origen p,cuenta_cruces g,
    card_filter_add_card_filter_not (fun i=>U i=D i),card_range]

theorem limites (g : Arbol z H N X D U) (p : Unicas N X) :
    N≤2*#(vertices N X D U) ∧ #(vertices N X D U)≤N := by
  have q : dobles N X D U ⊆ vertices N X D U := by
    rw [←union];exact inter_subset_union
  have := card_le_card q
  have := cuenta g p
  omega

end CodexBElPrecioExactoDeTodasLasUves
#print axioms CodexBElPrecioExactoDeTodasLasUves.propio
#print axioms CodexBElPrecioExactoDeTodasLasUves.cuenta_origen
#print axioms CodexBElPrecioExactoDeTodasLasUves.cuenta_cruces
#print axioms CodexBElPrecioExactoDeTodasLasUves.union
#print axioms CodexBElPrecioExactoDeTodasLasUves.cuenta
#print axioms CodexBElPrecioExactoDeTodasLasUves.limites
