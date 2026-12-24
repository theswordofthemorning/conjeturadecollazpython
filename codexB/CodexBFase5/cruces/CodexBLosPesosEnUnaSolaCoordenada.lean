import CodexBUnaCajaEnCualquierAltura

/- Codex B · R456. El peso cabe en la misma coordenada que el punto de llegada. Se guardan los encuentros simultáneos aunque se traslade todo el tramo. -/
namespace CodexBLosPesosEnUnaSolaCoordenada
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
open CodexBElPrecioDeUnCicloDesconocido (Periodico mult invierte empareja)
open CodexBLaMesetaDelMapa (Estable Bastan Acotado)
open CodexBUnaCajaEnCualquierAltura (Caja Mucho alto bajo sube)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2450000


open CodexBResiduoTrazo (tamano)
open CodexBElPrecioDeUnCicloDesconocido (corte propiedades)
variable {C : Finset ℕ}

def sitio (m n r : ℕ) := 3^peso (5*n) r*m+iterar (5*n) r

theorem intervalo (p : x<32^n*m) :
    3^peso (5*n) x*m≤sitio m n x ∧ sitio m n x<2*(3^peso (5*n) x*m) := by
  have e := tamano (r:=x) (J:=5*n) (b:=m) (by rw [CodexBUnaCajaEnCualquierAltura.ajuste];exact p)
  unfold sitio
  omega

theorem orden (p : x<32^n*m) (q : y<32^n*m) (h : peso (5*n) x<peso (5*n) y) :
    sitio m n x<sitio m n y := by
  have e := Nat.pow_le_pow_right (by decide : 0<3) (show peso (5*n) x+1≤peso (5*n) y from h)
  rw [pow_succ] at e
  have t := Nat.mul_le_mul_right m e
  rw [mul_right_comm _ 3 m] at t
  have a := intervalo p
  have b := intervalo q
  omega

theorem lee_peso (p : x<32^n*m) (q : y<32^n*m) (h : sitio m n x=sitio m n y) :
    peso (5*n) x=peso (5*n) y ∧ iterar (5*n) x = iterar (5*n) y := by
  rcases lt_trichotomy (peso (5*n) x) (peso (5*n) y) with l|l|l
  · exact ((orden p q l).ne h).elim
  · unfold sitio at h
    rw [l] at h
    exact ⟨l,Nat.add_left_cancel h⟩
  exact ((orden q p l).ne h.symm).elim

theorem sitio_menor (g : Caja a m n C) (p : ∀ x∈C, ¬Mucho a n x) (h : x∈C) :
    sitio m n (x-a)<2*(27^n*m) := by
  have u := (bajo g p h).1
  have v : 3^peso (5*n) (x-a)≤27^n :=
    (Nat.pow_le_pow_right (by decide : 0<3) u).trans (by rw [pow_mul];rfl)
  exact (intervalo (by have := g x h;omega : x-a<32^n*m)).2.trans_le
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ v))

theorem llegan (g : Caja (32^n*a) m n C) (h : x∈C) (l : y∈C)
    (e : sitio m n (x-32^n*a)=sitio m n (y-32^n*a)) :
    iterar (5*n) x = iterar (5*n) y := by
  obtain ⟨f,t⟩ := lee_peso (by have := g x h;omega) (by have := g y l;omega) e
  rw [sube (g x h).1,sube (g y l).1,f,t]

theorem pocos (g : Caja (32^n*a) m n C) (p : ∀ x∈C, ¬Mucho (32^n*a) n x)
    (d : Diferentes C) : #C≤2*(27^n*m)*(5*n+1) := by
  have w : #C≤#(range (2*(27^n*m)) ×ˢ range (5*n+1)) := by
    apply card_le_card_of_injOn (fun x=>(sitio m n (x-32^n*a),corte x (5*n)))
    · intro x h
      exact mem_product.mpr ⟨mem_range.mpr (sitio_menor g p h),
        mem_range.mpr (Nat.lt_succ_of_le (propiedades x _).1)⟩
    intro x u y v e
    obtain ⟨r,s⟩ := Prod.mk.inj e
    exact d x u y v (empareja (llegan g u v r) s)
  rwa [card_product,card_range,card_range] at w

end CodexBLosPesosEnUnaSolaCoordenada
#print axioms CodexBLosPesosEnUnaSolaCoordenada.intervalo
#print axioms CodexBLosPesosEnUnaSolaCoordenada.orden
#print axioms CodexBLosPesosEnUnaSolaCoordenada.lee_peso
#print axioms CodexBLosPesosEnUnaSolaCoordenada.sitio_menor
#print axioms CodexBLosPesosEnUnaSolaCoordenada.llegan
#print axioms CodexBLosPesosEnUnaSolaCoordenada.pocos
