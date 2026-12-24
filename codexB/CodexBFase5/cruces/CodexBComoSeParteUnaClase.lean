import CodexBElMaximoEnUnaSolaProgresion
import CodexBRepresentantesFinitos

/- Codex B · R452. Una clase identitaria sólo puede partirse en finitos grupos de primera V. Si escapa, hay uno solo. -/
namespace CodexBComoSeParteUnaClase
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2450000


open CodexBLaRelacionDePrimerEncuentro (gira orden)

def Repite (x : ℕ) := ∃ i j, i<j ∧ iterar i x = iterar j x

theorem primera (h : Identicos x y) : ∃ j, Hasta x (iterar j y) := by
  classical
  let P := fun i=>∃ j, iterar i x = iterar j y
  have ex : ∃ i, P i := (CodexBIdentidad.shortcut ..).mp h
  let i := Nat.find ex
  obtain ⟨j,e⟩ := Nat.find_spec ex
  change iterar i x = iterar j y at e
  refine ⟨j,i,e,?_⟩
  intro a l b t w
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le t.le
  have r := gira w.symm i
  have u := Nat.le_mul_of_pos_right i (show 0<k by omega)
  obtain ⟨v,q⟩ := Nat.exists_eq_add_of_le (by omega : i≤a+i*k)
  rw [q,sumar,e,←sumar] at r
  exact Nat.find_min ex l ⟨j+v,r.symm⟩

theorem sin_ciclo (p : ¬Repite y) (h : Identicos x y) : Juntas x y := by
  obtain ⟨j,g⟩ := primera h
  exact ⟨_,g,⟨j,rfl,fun a _ b l e=>p ⟨a,b,l,e⟩⟩⟩

theorem recorta (l : a<b) (h : iterar a y = iterar b y) (j : ℕ) :
    ∃ i<b, iterar i y = iterar j y := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases lt_or_ge j b with t|t
    · exact ⟨j,t,rfl⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le t
    obtain ⟨i,r,w⟩ := ih (a+n) (by omega)
    exact ⟨i,r,by rw [w,sumar,h,←sumar]⟩

theorem finitos (y : ℕ) : ∃ C : Finset ℕ, ∀ x, Identicos x y → ∃ z∈C, Juntas x z := by
  by_cases w : Repite y
  · obtain ⟨a,b,l,t⟩ := w
    refine ⟨(range b).image (fun i=>iterar i y),fun x h=>?_⟩
    obtain ⟨j,g⟩ := primera h
    obtain ⟨i,u,e⟩ := recorta l t j
    exact ⟨_,mem_image.mpr ⟨i,mem_range.mpr u,e⟩,_,g,inicio _⟩
  exact ⟨{y},fun x h=>⟨_,mem_singleton_self _,sin_ciclo w h⟩⟩

theorem varias (a : ℕ) :
    ∃ C : Finset ℕ, ∀ y≤a, ∀ x, Identicos x y → ∃ z∈C, Juntas x z := by
  induction a with
  | zero =>
    obtain ⟨C,g⟩ := finitos 0
    exact ⟨C,fun y t=>by rw [Nat.eq_zero_of_le_zero t]; exact g⟩
  | succ a ih =>
    obtain ⟨C,g⟩ := ih
    obtain ⟨D,v⟩ := finitos (a+1)
    refine ⟨C∪D,fun y l x h=>?_⟩
    rcases lt_or_eq_of_le l with t|rfl
    · obtain ⟨z,p,w⟩ := g y (by omega) x h
      exact ⟨z,mem_union_left _ p,w⟩
    obtain ⟨z,p,w⟩ := v x h
    exact ⟨z,mem_union_right _ p,w⟩

theorem todas_finitas (f : CodexBRepresentantesFinitos.Finitas) :
    ∃ C : Finset ℕ, ∀ x, 0<x → ∃ z∈C, Juntas x z := by
  obtain ⟨a,r⟩ := f
  obtain ⟨C,g⟩ := varias a
  refine ⟨C,fun x p=>?_⟩
  obtain ⟨y,_,l,h⟩ := r x p
  exact g y l x h

end CodexBComoSeParteUnaClase
#print axioms CodexBComoSeParteUnaClase.primera
#print axioms CodexBComoSeParteUnaClase.sin_ciclo
#print axioms CodexBComoSeParteUnaClase.recorta
#print axioms CodexBComoSeParteUnaClase.finitos
#print axioms CodexBComoSeParteUnaClase.varias
#print axioms CodexBComoSeParteUnaClase.todas_finitas
