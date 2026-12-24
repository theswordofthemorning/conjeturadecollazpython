import CodexBLosPesosEnUnaSolaCoordenada

/- Codex B · R457. Toda muestra de grupos diferentes en un bloque trasladado de longitud m por 32^n está sujeta a la misma cota. -/
namespace CodexBLaCotaQueViajaConElIntervalo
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
open CodexBLosPesosEnUnaSolaCoordenada (sitio sitio_menor llegan pocos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2450000


variable {C S : Finset ℕ}

theorem pendiente (n : ℕ) (l : 14≤n) :
    2*27*(5*(n+1)+1)≤29*(2*(5*n+1)) := by omega

theorem costo (n : ℕ) : 2*(5*n+1)*27^n≤53*29^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases l : 14≤n
    · calc
        _ = (2*27*(5*(n+1)+1))*27^n := by rw [pow_succ];ring
        _ ≤ (29*(2*(5*n+1)))*27^n := Nat.mul_le_mul_right _ (pendiente n l)
        _ = 29*(2*(5*n+1)*27^n) := by ring
        _ ≤ 29*(53*29^n) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ];ring
    interval_cases n <;> decide +kernel

theorem junta_cotas (n m : ℕ) : 29^n*m+2*(27^n*m)*(5*n+1)≤54*29^n*m := by
  have t := Nat.mul_le_mul_right m (costo n)
  rw [show 2*(27^n*m)*(5*n+1)=2*(5*n+1)*27^n*m by ring]
  rw [show 54*29^n*m=29^n*m+53*29^n*m by ring]
  exact Nat.add_le_add_left t _

theorem alineado (g : Caja (32^n*a) m n C) (d : Diferentes C) :
    #C≤54*29^n*m := by
  classical
  let P := Mucho (32^n*a) n
  have l := alto (C:=C.filter P) (a:=32^n*a) (m:=m) (n:=n)
    (fun x h=>g x (mem_filter.mp h).1) (fun x h=>(mem_filter.mp h).2)
  have v := pocos (C:=C.filter fun x=>¬P x) (a:=a) (m:=m) (n:=n)
    (fun x h=>g x (mem_filter.mp h).1) (fun x h=>(mem_filter.mp h).2)
    (fun x u y t=>d x (mem_filter.mp u).1 y (mem_filter.mp t).1)
  have w := Nat.add_le_add l v
  rw [card_filter_add_card_filter_not] at w
  exact w.trans (junta_cotas n m)

theorem traslada (g : Caja a m n C) :
    Caja (32^n*(a/32^n)) (m+1) n C := by
  intro x h
  have l := g x h
  have t := Nat.mod_add_div a (32^n)
  have u := Nat.mod_lt a (by positivity : 0<32^n)
  rw [Nat.mul_succ]
  omega

theorem cualquiera (g : Caja a m n C) (d : Diferentes C) :
    #C≤54*29^n*(m+1) := alineado (traslada g) d

theorem grupos_le (g : Caja a m n S) (p : Viajeros S) :
    grupos S≤54*29^n*(m+1) := by
  obtain ⟨_,C,t,_⟩ := descompone p
  rw [CodexBElDeficitQueNuncaDisminuye.cuenta p t]
  exact cualquiera (a:=a) (fun x r=>g x (t.1 r)) t.2.1

end CodexBLaCotaQueViajaConElIntervalo
#print axioms CodexBLaCotaQueViajaConElIntervalo.pendiente
#print axioms CodexBLaCotaQueViajaConElIntervalo.costo
#print axioms CodexBLaCotaQueViajaConElIntervalo.junta_cotas
#print axioms CodexBLaCotaQueViajaConElIntervalo.alineado
#print axioms CodexBLaCotaQueViajaConElIntervalo.traslada
#print axioms CodexBLaCotaQueViajaConElIntervalo.cualquiera
#print axioms CodexBLaCotaQueViajaConElIntervalo.grupos_le
