import CodexBComoSeParteUnaClase

/- Codex B · R453. El número de primeras V que faltan deja de crecer si y sólo si una lista finita cubre a todos los positivos por igualdad identitaria. -/
namespace CodexBLaMesetaDelMapa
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
open CodexBLaFormulaParaCualquierMuestra (descompone cantidad_le formula)
open CodexBEncuentroDieciseis (grande)
open IgualdadIdentitaria (identicos_trans identicos_symm)
open CodexBElDeficitQueNuncaDisminuye (grupos total crece faltan completo identidad cierra escapan)
open CodexBElMaximoEnUnaSolaProgresion (serie frente fila pertenece empieza todas aumenta largo copia permanente arbitrariamente)
open CodexBComoSeParteUnaClase (Repite sin_ciclo todas_finitas)
open CodexBRepresentantesFinitos (Finitas)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2450000


variable {C S V : Finset ℕ}
def Acotado (a m : ℕ) := ∃ K : ℕ, ∀ N, grupos (frente a m N)≤K
def Estable (a m : ℕ) := ∃ K : ℕ, ∀ N≥K, grupos (frente a m N)=grupos (frente a m K)
def Bastan (a m : ℕ) := ∃ K : ℕ, ∀ n, ∃ y∈frente a m K, Juntas (serie a m n) y

theorem agrega (d : Diferentes C) (e : ¬∃ y∈C, Juntas x y) :
    x∉C ∧ Diferentes (insert x C) := by
  refine ⟨fun l=>e ⟨_,l,reflexiva x⟩,?_⟩
  intro i a j b h
  rcases mem_insert.mp a with rfl|ha <;> rcases mem_insert.mp b with rfl|hb
  · rfl
  · exact (e ⟨_,hb,h⟩).elim
  · exact (e ⟨_,ha,sim h⟩).elim
  exact d i ha j hb h

theorem iguales (p : Viajeros V) (t : S⊆V) (h : grupos V≤grupos S) : Cubre S V := by
  obtain ⟨_,C,g,_⟩ := descompone (show Viajeros S from fun x l=>p x (t l))
  obtain ⟨_,D,w,_⟩ := descompone p
  intro x u
  by_contra e
  have r := agrega g.2.1 (show ¬∃ y∈C, Juntas x y by
    rintro ⟨y,l,b⟩
    exact e ⟨_,g.1 l,b⟩)
  have m := cantidad_le r.2 (insert_subset u (Subset.trans g.1 t)) w.2.2
  rw [card_insert_of_notMem r.1] at m
  rw [CodexBElDeficitQueNuncaDisminuye.cuenta p w,
    CodexBElDeficitQueNuncaDisminuye.cuenta (fun x l=>p x (t l)) g] at h
  omega

theorem vuelta (s : Viajeros S) (v : Cubre C S) : grupos S≤#C := by
  obtain ⟨_,D,g,_⟩ := descompone s
  rw [CodexBElDeficitQueNuncaDisminuye.cuenta s g]
  exact cantidad_le g.2.1 g.1 v

theorem acotado (p : viajero a) (m : ℕ) (f : Finitas) : Acotado a m := by
  obtain ⟨C,h⟩ := todas_finitas f
  exact ⟨#C,fun N=>vuelta (todas p m N) (fun x l=>h x (by
    have := grande (todas p m N x l)
    omega))⟩

theorem tope {f : ℕ → ℕ} (k : ℕ) (l : ∀ i, f i≤k) : ∃ i, ∀ j, f j≤f i := by
  induction k with
  | zero => exact ⟨0,fun j=>(l j).trans (Nat.zero_le _)⟩
  | succ k ih =>
    by_cases h : ∃ i, f i=k+1
    · obtain ⟨i,t⟩ := h
      exact ⟨i,fun j=>(l j).trans t.ge⟩
    exact ih (fun i=>Nat.le_of_lt_succ (lt_of_le_of_ne (l i) (fun e=>h ⟨i,e⟩)))

theorem estabiliza (p : viajero a) (e : Acotado a m) : Estable a m := by
  obtain ⟨k,l⟩ := e
  obtain ⟨i,t⟩ := tope k l
  exact ⟨i,fun j h=>le_antisymm (t j) (crece (todas p m j) (aumenta h))⟩

theorem bastan (p : viajero a) (e : Estable a m) : Bastan a m := by
  obtain ⟨k,l⟩ := e
  refine ⟨k,fun n=>?_⟩
  exact iguales (todas p m (max k n)) (aumenta (le_max_left ..))
    (l _ (le_max_left ..)).le _ (pertenece (le_max_right ..))

theorem finitas (p : viajero a) (l : 0<m) (e : Bastan a m) : Finitas := by
  obtain ⟨k,t⟩ := e
  refine ⟨(frente a m k).sup id,fun x g=>?_⟩
  obtain ⟨i,f⟩ := copia a l g
  obtain ⟨y,h,r⟩ := t i
  exact ⟨y,by have := grande (todas p m k y h); omega,le_sup (f:= id) h,
    identicos_trans (identicos_symm f) (identidad r)⟩

theorem equivale (p : viajero a) (l : 0<m) :
    (Finitas ↔ Acotado a m) ∧ (Finitas ↔ Estable a m) ∧ (Finitas ↔ Bastan a m) :=
  ⟨⟨acotado p m,fun e=>finitas p l (bastan p (estabiliza p e))⟩,
   ⟨fun e=>estabiliza p (acotado p m e),fun e=>finitas p l (bastan p e)⟩,
   ⟨fun e=>bastan p (estabiliza p (acotado p m e)),finitas p l⟩⟩

end CodexBLaMesetaDelMapa
#print axioms CodexBLaMesetaDelMapa.agrega
#print axioms CodexBLaMesetaDelMapa.iguales
#print axioms CodexBLaMesetaDelMapa.vuelta
#print axioms CodexBLaMesetaDelMapa.acotado
#print axioms CodexBLaMesetaDelMapa.tope
#print axioms CodexBLaMesetaDelMapa.estabiliza
#print axioms CodexBLaMesetaDelMapa.bastan
#print axioms CodexBLaMesetaDelMapa.finitas
#print axioms CodexBLaMesetaDelMapa.equivale
