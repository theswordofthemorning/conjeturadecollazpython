import CodexBSepararElBosqueEnArboles

/- Codex B · R449. Resta exacta sin hipótesis sobre ciclos o escapes. Cada grupo de primeros encuentros descuenta una unidad del censo de vértices. -/
namespace CodexBLaFormulaParaCualquierMuestra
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
open CodexBSepararElBosqueEnArboles (UnGrupo Aparte Diferentes Cubre Representa raiz cantidad distintos separados)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 3300000

variable {S V C B' : Finset ℕ}

theorem inserta (a : Aparte S V) (u : UnGrupo S) (l : x∈S) (g : Representa C V) :
    Representa (insert x C) (S∪V) := by
  obtain ⟨r,t,w⟩ := g
  refine ⟨?_,?_,?_⟩
  · intro y h
    rcases mem_insert.mp h with rfl|e
    · exact mem_union_left _ l
    exact mem_union_right _ (r e)
  · intro i h j p b
    rcases mem_insert.mp h with rfl|e <;> rcases mem_insert.mp p with y|f
    · exact y.symm
    · exact (a _ l _ (r f) b).elim
    · subst j
      exact (a _ l _ (r e) (sim b)).elim
    exact t _ e _ f b
  intro i h
  rcases mem_union.mp h with e|e
  · exact ⟨x,mem_insert_self ..,u _ e _ l⟩
  obtain ⟨z,p,b⟩ := w _ e
  exact ⟨z,mem_insert_of_mem p,b⟩

theorem descompone (s : Viajeros S) :
    (uves S).Finite ∧ ∃ C, Representa C S ∧ (uves S).ncard+#C=#S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|⟨x,r⟩
    · subst S
      have w : uves ∅=∅ := by ext; simp [uves]
      rw [w]
      exact ⟨Set.finite_empty,∅,⟨Subset.rfl,by simp [Diferentes],by simp [Cubre]⟩,by simp⟩
    let A := S.filter (fun y=>Juntas x y)
    let B := S.filter (fun y=>¬Juntas x y)
    have l : x∈A := mem_filter.mpr ⟨r,reflexiva x⟩
    have h : x∉B := fun w=>(mem_filter.mp w).2 (reflexiva _)
    have a : Aparte A B := fun i p j q w=>
      (mem_filter.mp q).2 (trans (mem_filter.mp p).2 w)
    have t : UnGrupo A := fun i p j q=>trans (sim (mem_filter.mp p).2) (mem_filter.mp q).2
    have u : B ⊂ S := ⟨filter_subset ..,fun w=>h (w r)⟩
    have p : A∪B=S := filter_union_filter_not_eq _ _
    obtain ⟨v,C,g,k⟩ := ih B u (fun i t=>s _ (u.1 t))
    obtain ⟨j,b⟩ := cantidad t ⟨x,l⟩ (fun i t=>s _ (mem_filter.mp t).1)
    have q := CodexBSepararElBosqueEnArboles.suma a
    have c : x∉C := fun e=>h (g.1 e)
    rw [p] at q
    have g₁ := inserta a t l g
    rw [p] at g₁
    have d := card_union_of_disjoint (separados a)
    rw [p] at d
    rw [q]
    refine ⟨j.union v,_,g₁,?_⟩
    rw [Set.ncard_union_eq (distintos a) j v,card_insert_of_notMem c]
    omega

theorem cantidad_le (g : Diferentes C) (h : C⊆S) (p : Cubre B' S) : #C≤#B' := by
  classical
  have e : ∀ x, ∃ y, x∈C → y∈B' ∧ Juntas x y := by
    intro x
    by_cases u : x∈C
    · obtain ⟨y,l,t⟩ := p x (h u)
      exact ⟨y,fun _=>⟨l,t⟩⟩
    exact ⟨x,fun r=>(u r).elim⟩
  choose f t using e
  apply card_le_card_of_injOn f (fun x l=>(t x l).1)
  intro x r y u w
  have l := (t x r).2
  rw [w] at l
  exact g x r y u (trans l (sim (t y u).2))

theorem formula (s : Viajeros S) (v : Representa C S) :
    (uves S).ncard+#C=#S := by
  obtain ⟨_,B,g,t⟩ := descompone s
  have p := cantidad_le g.2.1 g.1 v.2.2
  have q := cantidad_le v.2.1 v.1 g.2.2
  omega

end CodexBLaFormulaParaCualquierMuestra
#print axioms CodexBLaFormulaParaCualquierMuestra.inserta
#print axioms CodexBLaFormulaParaCualquierMuestra.descompone
#print axioms CodexBLaFormulaParaCualquierMuestra.cantidad_le
#print axioms CodexBLaFormulaParaCualquierMuestra.formula
