import CodexBLaFormulaParaCualquierMuestra

/- Codex B · R450. Al añadir viajeros el número absoluto de grupos de primera V nunca disminuye. La igualdad al máximo identifica un único grupo. -/
namespace CodexBElDeficitQueNuncaDisminuye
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2450000

variable {S V C : Finset ℕ}

noncomputable def grupos (S : Finset ℕ) := #S-(uves S).ncard

theorem total (p : Viajeros S) : grupos S+(uves S).ncard=#S := by
  obtain ⟨_,C,_,h⟩ := descompone p
  unfold grupos
  omega

theorem cuenta (p : Viajeros S) (h : Representa C S) : grupos S=#C := by
  have := formula p h
  unfold grupos
  omega

theorem crece (p : Viajeros V) (t : S⊆V) : grupos S≤grupos V := by
  have v : Viajeros S := fun x h=>p x (t h)
  obtain ⟨_,A,g,_⟩ := descompone v
  obtain ⟨_,B,r,_⟩ := descompone p
  rw [cuenta v g,cuenta p r]
  exact cantidad_le g.2.1 (Subset.trans g.1 t) r.2.2

theorem faltan (p : Viajeros S) (l : x∈S) (t : y∈S) (w : ¬Juntas x y) : 2≤grupos S := by
  obtain ⟨_,B,r,_⟩ := descompone p
  obtain ⟨a,u,h⟩ := r.2.2 _ l
  obtain ⟨b,v,e⟩ := r.2.2 _ t
  have d : a≠b := by
    rintro rfl
    exact w (trans h (sim e))
  rw [cuenta p r]
  by_contra! t₁
  exact d (card_le_one.mp (by omega : #B≤1) _ u _ v)

theorem completo (p : Viajeros S) (t : S.Nonempty) :
    (uves S).ncard+1=#S ↔ UnGrupo S := by
  refine ⟨fun h x u y v=>?_,fun g=>(cantidad g t p).2⟩
  by_contra w
  have := faltan p u v w
  have := total p
  omega

theorem identidad (h : Juntas x y) : Identicos x y := by
  obtain ⟨i,j,e⟩ := ambas.mp h
  exact (CodexBIdentidad.shortcut ..).mpr ⟨i,j,e.1⟩

theorem dos (p : viajero x) (t : LlegaA1 x) : Hasta x 2 := by
  have l := grande p
  obtain ⟨d,e⟩ := (CodexBLaEntradaPorElCuatro.existe (by omega : 0<x)).mp t
  cases d with
  | zero =>
    have := e.1
    rw [iterar] at this
    omega
  | succ d => exact ⟨_,(CodexBLaEntradaPorElCuatro.ultimo e).2,previas e⟩

theorem cierra (p : Viajeros S) (q : S.Nonempty) (t : ∀ x∈S, LlegaA1 x) :
    (uves S).ncard+1=#S :=
  (CodexBUnaUveMenosQueSemillas.cuenta (z:=2) q p (fun x h=>dos (p x h) (t x h))).2

theorem escapan (p : Viajeros S) (t : S.Nonempty) (g : ∀ x∈S, ∀ n, Distintos x n)
    (q : ∀ x∈S, ∀ y∈S, Identicos x y) : (uves S).ncard+1=#S := by
  apply (completo p t).mpr
  intro x u y v
  obtain ⟨i,j,w⟩ := (CodexBIdentidad.shortcut ..).mp (q x u y v)
  exact ⟨_,⟨i,rfl,libre (g x u) i⟩,⟨j,w.symm,libre (g y v) j⟩⟩

end CodexBElDeficitQueNuncaDisminuye
#print axioms CodexBElDeficitQueNuncaDisminuye.total
#print axioms CodexBElDeficitQueNuncaDisminuye.cuenta
#print axioms CodexBElDeficitQueNuncaDisminuye.crece
#print axioms CodexBElDeficitQueNuncaDisminuye.faltan
#print axioms CodexBElDeficitQueNuncaDisminuye.completo
#print axioms CodexBElDeficitQueNuncaDisminuye.identidad
#print axioms CodexBElDeficitQueNuncaDisminuye.dos
#print axioms CodexBElDeficitQueNuncaDisminuye.cierra
#print axioms CodexBElDeficitQueNuncaDisminuye.escapan
