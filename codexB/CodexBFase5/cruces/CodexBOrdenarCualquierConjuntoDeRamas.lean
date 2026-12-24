import CodexBCadaVecinoAportaUnaUveDistinta

/- Codex B · R445. Construcción del orden de las ramas y de la coordenada de cada pareja vecina para un conjunto finito, sin suponer el orden de entrada. -/
namespace CodexBOrdenarCualquierConjuntoDeRamas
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 3000000

variable {S : Finset ℕ}

def Enumera (S : Finset ℕ) (N : ℕ) (X : ℕ → ℕ) :=
  Unicas N X ∧ ∀ x, x∈S ↔ ∃ i≤N, X i=x

theorem permuta (R : ℕ → ℕ → ℤ) (S : Finset ℕ) :
    ∃ L : List ℕ, L.Nodup ∧ L.length=#S ∧ (∀ x, x∈L ↔ x∈S) ∧
      List.Pairwise (fun x y=>Orden (R x) (R y)) L := by
  classical
  let f : ℕ → ℕ → Bool := fun x y=>decide (Orden (R x) (R y))
  have t : ∀ a b c, f a b=true → f b c=true → f a c=true := by
    simp only [f,decide_eq_true_eq]
    exact fun _ _ _=>CodexBTodasLasParejasPorLosVecinos.trans
  have r : ∀ a b, (f a b || f b a)=true := by
    simp only [f,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _=>CodexBTodasLasParejasPorLosVecinos.total _ _
  have u := List.mergeSort_perm S.toList f
  refine ⟨_,u.nodup_iff.mpr S.nodup_toList,u.length_eq.trans S.length_toList,
    fun x=>u.mem_iff.trans mem_toList,?_⟩
  simpa only [f,decide_eq_true_eq] using List.pairwise_mergeSort t r S.toList

theorem ordenada (p : #S=N+1) (R : ℕ → ℕ → ℤ) :
    ∃ X, Enumera S N X ∧ ∀ i<N, Orden (R (X i)) (R (X (i+1))) := by
  obtain ⟨L,t,h,g,w⟩ := permuta R S
  let X := fun i=>if e : i<L.length then L[i] else 0
  have e (i : ℕ) (q : i<L.length) : X i=L[i] := by unfold X;rw [dite_eq_left q]
  refine ⟨X,⟨?_,?_⟩,?_⟩
  · intro i j a b v
    have u : i<L.length := by omega
    have z : j<L.length := by omega
    rw [e i u,e j z] at v
    have r := (List.nodup_iff_injective_get.mp t) (a₁:=⟨i,u⟩) (a₂:=⟨j,z⟩) v
    exact congrArg Fin.val r
  · intro x
    rw [←g,List.mem_iff_getElem]
    constructor
    · rintro ⟨i,v,rfl⟩
      exact ⟨i,by omega,e i v⟩
    rintro ⟨i,v,rfl⟩
    exact ⟨i,by omega,(e i (by omega)).symm⟩
  intro i l
  rw [e i (by omega),e (i+1) (by omega)]
  exact (List.pairwise_iff_getElem.mp w) _ _ _ _ (by omega)

theorem borde (H x i y j : ℕ) :
    ∃ n, ∀ u, Comparte (camino H x i) (camino H y j) u ↔ u≤n := by
  classical
  let s := (range (i+1)).filter (fun u=>Comparte (camino H x i) (camino H y j) u)
  have l : 0∈s := mem_filter.mpr ⟨mem_range.mpr (by omega),fun k t=>by omega⟩
  obtain ⟨n,t,r⟩ := exists_max_image s id ⟨0,l⟩
  have v := (mem_filter.mp t).2
  refine ⟨n,fun u=>⟨fun a=>?_,fun w k b=>v _ (by omega)⟩⟩
  have q := (CodexBOrdenPorTritosDesdeLaRaiz.prefijo ..).mp a
  exact r u (mem_filter.mpr ⟨mem_range.mpr (by omega),a⟩)

end CodexBOrdenarCualquierConjuntoDeRamas
#print axioms CodexBOrdenarCualquierConjuntoDeRamas.permuta
#print axioms CodexBOrdenarCualquierConjuntoDeRamas.ordenada
#print axioms CodexBOrdenarCualquierConjuntoDeRamas.borde
