import CodexBLaRelacionDePrimerEncuentro

/- Codex B · R448. En cualquier fragmento finito, pertenecer todos al mismo grupo de primer encuentro equivale a disponer de un vértice común sin vueltas anteriores. -/
namespace CodexBSepararElBosqueEnArboles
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
open CodexBCadaVecinoAportaUnaUveDistinta (bifurcacion exacto inyectiva)
open CodexBOrdenarCualquierConjuntoDeRamas (Enumera ordenada borde)
open CodexBUnaUveMenosQueSemillas (Hasta Todos uves Viajeros simetria)
open CodexBLaRelacionDePrimerEncuentro (Juntas inicio sigue comparables reflexiva sim trans previa una ambas)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2450000

variable {S V C : Finset ℕ}

def UnGrupo (S : Finset ℕ) := ∀ x∈S, ∀ y∈S, Juntas x y
def Aparte (S V : Finset ℕ) := ∀ x∈S, ∀ y∈V, ¬Juntas x y
def Diferentes (C : Finset ℕ) := ∀ x∈C, ∀ y∈C, Juntas x y → x=y
def Cubre (C S : Finset ℕ) := ∀ x∈S, ∃ y∈C, Juntas x y
def Representa (C S : Finset ℕ) := C⊆S ∧ Diferentes C ∧ Cubre C S

theorem raiz (x : ℕ) (h : ∀ y∈S, Juntas x y) : ∃ z, Hasta x z ∧ Todos S z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x,inicio x,fun i u=>by simp at u⟩
  | @insert y S _ ih =>
    obtain ⟨a,r,f⟩ := ih (fun k t=>h k (mem_insert_of_mem t))
    obtain ⟨b,v,g⟩ := h y (mem_insert_self ..)
    rcases comparables r v with e|e
    · refine ⟨b,v,?_⟩
      intro w u
      rcases mem_insert.mp u with rfl|p
      · exact g
      exact sigue (f w p) e
    refine ⟨a,r,?_⟩
    intro w u
    rcases mem_insert.mp u with rfl|p
    · exact sigue g e
    exact f w p

theorem junta (g : UnGrupo S) (h : S.Nonempty) : ∃ z, Todos S z := by
  obtain ⟨x,u⟩ := h
  obtain ⟨z,_,t⟩ := raiz x (g x u)
  exact ⟨z,t⟩

theorem cantidad (g : UnGrupo S) (h : S.Nonempty) (u : Viajeros S) :
    (uves S).Finite ∧ (uves S).ncard+1=#S := by
  obtain ⟨z,e⟩ := junta g h
  exact CodexBUnaUveMenosQueSemillas.cuenta h u e

theorem suma (a : Aparte S V) : uves (S∪V)=uves S ∪ uves V := by
  ext w
  constructor
  · rintro ⟨x,r,y,t,l,i,j,h,e⟩
    rcases mem_union.mp r with u|u <;> rcases mem_union.mp t with v|v
    · exact Or.inl ⟨_,u,_,v,l,_,_,h,e⟩
    · exact (a _ u _ v (una h)).elim
    · exact (a _ v _ u (sim (una h))).elim
    exact Or.inr ⟨_,u,_,v,l,_,_,h,e⟩
  rintro (⟨x,r,y,t,l,i,j,h,e⟩|⟨x,r,y,t,l,i,j,h,e⟩)
  · exact ⟨_,mem_union_left _ r,_,mem_union_left _ t,l,_,_,h,e⟩
  exact ⟨_,mem_union_right _ r,_,mem_union_right _ t,l,_,_,h,e⟩

theorem distintos (a : Aparte S V) : Disjoint (uves S) (uves V) := by
  rw [Set.disjoint_left]
  rintro w ⟨x,r,_,_,_,i,_,k,e⟩ ⟨y,t,_,_,_,j,_,b,u⟩
  exact a _ r _ t ⟨w,⟨i,e,previa k⟩,⟨j,u,previa b⟩⟩

theorem separados (a : Aparte S V) : Disjoint S V := by
  rw [disjoint_left]
  exact fun _ h t=>a _ h _ t (reflexiva _)

end CodexBSepararElBosqueEnArboles
#print axioms CodexBSepararElBosqueEnArboles.raiz
#print axioms CodexBSepararElBosqueEnArboles.junta
#print axioms CodexBSepararElBosqueEnArboles.cantidad
#print axioms CodexBSepararElBosqueEnArboles.suma
#print axioms CodexBSepararElBosqueEnArboles.distintos
#print axioms CodexBSepararElBosqueEnArboles.separados
