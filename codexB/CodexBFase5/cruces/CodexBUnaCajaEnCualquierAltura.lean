import CodexBElPrecioDeUnCicloDesconocido
import CodexBNuevesCota

/- Codex B · R455. Un bloque de corte 32^n se traslada a cualquier altura conservando el peso y todas las coincidencias a igual peso. -/
namespace CodexBUnaCajaEnCualquierAltura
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2450000


open CuentaTreinta (muchos cuantos)
open CodexBResiduoTrazo (tamano)
open CodexBElPrecioDeUnCicloDesconocido (corte propiedades)
variable {C : Finset ℕ}

def Caja (a m n : ℕ) (C : Finset ℕ) :=
  ∀ x∈C, a≤x ∧ x<a+32^n*m

def Mucho (a n x : ℕ) := 3*n<peso (5*n) (x-a)

theorem ajuste (n : ℕ) : 2^(5*n)=32^n := by rw [pow_mul];rfl

theorem alto (g : Caja a m n C) (p : ∀ x∈C, Mucho a n x) : #C≤29^n*m := by
  have w : #C≤#(muchos n ×ˢ range m) := by
    apply card_le_card_of_injOn (fun x=>((x-a)%32^n,(x-a)/32^n))
    · intro x h
      have e := (alzar (5*n) ((x-a)%32^n) ((x-a)/32^n)).2
      rw [ajuste,Nat.mod_add_div] at e
      have z := g x h
      have v : 0<32^n := by positivity
      refine mem_product.mpr ⟨?_,mem_range.mpr ((Nat.div_lt_iff_lt_mul v).mpr
        (by rw [mul_comm];omega))⟩
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ v),e ▸ p x h⟩
    intro x u y v e
    have l := g x u
    have t := g y v
    change (_,_) = (_,_) at e
    obtain ⟨b,c⟩ := Prod.mk.inj e
    have w := Nat.mod_add_div (x-a) (32^n)
    rw [b,c,Nat.mod_add_div] at w
    omega
  rw [card_product,card_range] at w
  exact w.trans (Nat.mul_le_mul_right _ (cuantos n))

theorem bajo (g : Caja a m n C) (p : ∀ x∈C, ¬Mucho a n x) (h : x∈C) :
    peso (5*n) (x-a)≤3*n ∧ iterar (5*n) (x-a)<27^n*m := by
  have u : peso (5*n) (x-a)≤3*n := le_of_not_gt (p x h)
  have l := g x h
  have e := tamano (r:=x-a) (J:=5*n) (b:=m) (by rw [ajuste];omega)
  have v : 3^peso (5*n) (x-a)≤27^n :=
    (Nat.pow_le_pow_right (by decide : 0<3) u).trans (by rw [pow_mul];rfl)
  exact ⟨u,e.trans_le (Nat.mul_le_mul_right _ v)⟩

theorem sube (l : 32^n*a≤x) :
    iterar (5*n) x = iterar (5*n) (x-32^n*a)+3^peso (5*n) (x-32^n*a)*a := by
  have e := (alzar (5*n) (x-32^n*a) a).1
  rwa [ajuste,Nat.sub_add_cancel l] at e

theorem pocos (g : Caja (32^n*a) m n C) (p : ∀ x∈C, ¬Mucho (32^n*a) n x)
    (d : Diferentes C) : #C≤(3*n+1)*(27^n*m)*(5*n+1) := by
  have w : #C≤#((range (3*n+1) ×ˢ range (27^n*m)) ×ˢ range (5*n+1)) := by
    apply card_le_card_of_injOn (fun x=>
       ((peso (5*n) (x-32^n*a),iterar (5*n) (x-32^n*a)),corte x (5*n)))
    · intro x h
      obtain ⟨u,t⟩ := bajo g p h
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le u),
        mem_range.mpr t⟩,mem_range.mpr (Nat.lt_succ_of_le (propiedades x _).1)⟩
    intro x u y v e
    obtain ⟨r,s⟩ := Prod.mk.inj e
    obtain ⟨t,l⟩ := Prod.mk.inj r
    exact d x u y v (empareja (by rw [sube (g x u).1,sube (g y v).1,l,t]) s)
  rwa [card_product,card_product,card_range,card_range,card_range] at w

end CodexBUnaCajaEnCualquierAltura
#print axioms CodexBUnaCajaEnCualquierAltura.ajuste
#print axioms CodexBUnaCajaEnCualquierAltura.alto
#print axioms CodexBUnaCajaEnCualquierAltura.bajo
#print axioms CodexBUnaCajaEnCualquierAltura.sube
#print axioms CodexBUnaCajaEnCualquierAltura.pocos
