import CodexBLaMesetaDelMapa

/- Codex B · R454. Con fecha k y punto final fijos hay a lo sumo k+1 grupos de primera V, aun sin conocer los ciclos. -/
namespace CodexBElPrecioDeUnCicloDesconocido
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


open scoped Classical
def Periodico (x : ℕ) := ∃ n, 0<n ∧ iterar n x=x

theorem mult (h : iterar n x=x) (t : ℕ) : iterar (t*n) x=x := by
  induction t with
  | zero => rw [zero_mul, iterar]
  | succ t ih => rw [Nat.succ_mul,sumar,ih,h]

theorem invierte (p : Periodico x) (q : Periodico y) (e : iterar k x = iterar k y) :
    x=y := by
  obtain ⟨a,l,f⟩ := p
  obtain ⟨b,t,g⟩ := q
  have v : k≤k*b*a := (Nat.le_mul_of_pos_right k t).trans (Nat.le_mul_of_pos_right _ l)
  obtain ⟨u,h⟩ := Nat.exists_eq_add_of_le v
  have r := mult f (k*b)
  have s := mult g (k*a)
  rw [mul_right_comm k a b] at s
  rw [h,sumar,e,←sumar,←h,s] at r
  exact r.symm

theorem existe (x k : ℕ) : ∃ i, i=k ∨ Periodico (iterar i x) :=
  ⟨k,Or.inl rfl⟩

noncomputable def corte (x k : ℕ) := Nat.find (existe x k)

theorem propiedades (x k : ℕ) :
    corte x k≤k ∧ SinVuelta x (corte x k) ∧ (corte x k=k ∨ Periodico (iterar (corte x k) x)) := by
  refine ⟨Nat.find_min' (existe x k) (Or.inl rfl),?_,Nat.find_spec (existe x k)⟩
  intro a h b l e
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l.le
  rw [sumar] at e
  exact Nat.find_min (existe x k) h (Or.inr ⟨u,by omega,e.symm⟩)

theorem empareja (f : iterar k x = iterar k y) (e : corte x k=corte y k) :
    Juntas x y := by
  obtain ⟨l,p,u⟩ := propiedades x k
  obtain ⟨_,q,v⟩ := propiedades y k
  rw [←e] at q v
  have w : iterar (corte x k) x = iterar (corte x k) y := by
    rcases u with h|h
    · rwa [h]
    rcases v with g|g
    · rwa [g]
    apply invierte (k:=k-corte x k) h g
    rw [←sumar,←sumar,Nat.add_sub_of_le l,f]
  exact ⟨_,⟨_,w,p⟩,⟨_,rfl,q⟩⟩

theorem cuenta {C : Finset ℕ} (d : Diferentes C) (p : ∀ x∈C, iterar k x<L) :
    #C≤L*(k+1) := by
  have h : #C≤#(range L ×ˢ range (k+1)) := by
    apply card_le_card_of_injOn (fun x=>(iterar k x,corte x k))
    · intro x a
      exact mem_product.mpr ⟨mem_range.mpr (p x a),mem_range.mpr
        (Nat.lt_succ_of_le (propiedades x k).1)⟩
    intro x a y b e
    exact d x a y b (empareja (congrArg Prod.fst e) (congrArg Prod.snd e))
  rwa [card_product,card_range,card_range] at h

end CodexBElPrecioDeUnCicloDesconocido
#print axioms CodexBElPrecioDeUnCicloDesconocido.mult
#print axioms CodexBElPrecioDeUnCicloDesconocido.invierte
#print axioms CodexBElPrecioDeUnCicloDesconocido.existe
#print axioms CodexBElPrecioDeUnCicloDesconocido.propiedades
#print axioms CodexBElPrecioDeUnCicloDesconocido.empareja
#print axioms CodexBElPrecioDeUnCicloDesconocido.cuenta
