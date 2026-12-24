import CodexBElDeficitQueNuncaDisminuye
import CodexBCualquierProgresion

/- Codex B · R451. Basta medir la cantidad de primeras V distintas en tramos cada vez mayores de una sola progresión de viajeros. -/
namespace CodexBElMaximoEnUnaSolaProgresion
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2450000


def serie (a m i : ℕ) := a+589824*(m*i)
def frente (a m N : ℕ) := (range (N+1)).image (serie a m)

theorem fila (p : viajero a) (m i : ℕ) : viajero (serie a m i) := by
  unfold viajero serie
  rw [Nat.add_mul_mod_self_left]
  exact p

theorem pertenece (l : i≤N) : serie a m i∈frente a m N :=
  mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩

theorem empieza (a m N : ℕ) : (frente a m N).Nonempty :=
  ⟨_,pertenece (Nat.zero_le _)⟩

theorem todas (p : viajero a) (m N : ℕ) : Viajeros (frente a m N) := by
  intro x h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact fila p m i

theorem aumenta (l : i≤N) : frente a m i ⊆ frente a m N :=
  image_mono (serie a m) (range_mono (by omega : i+1≤N+1))

theorem largo (h : 0<m) (a N : ℕ) : #(frente a m N) = N+1 := by
  have e : Function.Injective (serie a m) := by
    intro i j v
    unfold serie at v
    exact Nat.eq_of_mul_eq_mul_left h (by omega)
  rw [frente,card_image_of_injective _ e,card_range]

theorem copia (a : ℕ) (h : 0<m) (p : 0<x) : ∃ i, Identicos (serie a m i) x := by
  obtain ⟨j,v⟩ := CodexBUmbralDeVentanas.unidad x p
  obtain ⟨d,f⟩ := CodexBCualquierProgresion.potencias (by positivity : 0<589824*m) v a
  obtain ⟨n,k,_,e⟩ := f 0
  refine ⟨n,(CodexBIdentidad.shortcut ..).mpr ⟨d+k,j,?_⟩⟩
  rw [sumar,serie,← mul_assoc,e,CodexBCopiasEnProgresion.quita]

theorem dos_clases (a : ℕ) (h : 0<m) (c : ¬Collatz) :
    ∃ i j, ¬Identicos (serie a m i) (serie a m j) := by
  unfold Collatz at c
  push Not at c
  obtain ⟨x,p,f⟩ := c
  obtain ⟨i,l⟩ := copia a h (show 0<x by omega)
  obtain ⟨j,r⟩ := copia a h (by decide : 0<1)
  exact ⟨i,j,fun w=>f ((llega_a_1_iff x).mpr (identicos_trans (identicos_symm l)
    (identicos_trans w r)))⟩

theorem permanente (p : viajero a) (h : 0<m) (c : ¬Collatz) :
    ∃ B : ℕ, ∀ N≥B, (uves (frente a m N)).ncard<N := by
  obtain ⟨i,j,w⟩ := dos_clases a h c
  refine ⟨max i j,fun N t=>?_⟩
  have g := faltan (todas p m N) (pertenece (by omega : i≤N)) (pertenece (by omega : j≤N))
    (fun e=>w (identidad e))
  have l := total (todas p m N)
  rw [largo h] at l
  omega

theorem todos (p : viajero a) (h : 0<m) (c : Collatz) (N : ℕ) :
    (uves (frente a m N)).ncard=N := by
  have v := todas p m N
  have l := cierra v (empieza ..) (fun x t=>c x (by have := grande (v x t); omega))
  rw [largo h] at l
  omega

theorem arbitrariamente (p : viajero a) (h : 0<m) :
    Collatz ↔ ∀ B : ℕ, ∃ N≥B, (uves (frente a m N)).ncard=N := by
  refine ⟨fun c B=>⟨B,le_rfl,todos p h c B⟩,fun e=>?_⟩
  by_contra c
  obtain ⟨B,w⟩ := permanente p h c
  obtain ⟨N,l,r⟩ := e B
  exact (w N l).ne r

end CodexBElMaximoEnUnaSolaProgresion
#print axioms CodexBElMaximoEnUnaSolaProgresion.fila
#print axioms CodexBElMaximoEnUnaSolaProgresion.pertenece
#print axioms CodexBElMaximoEnUnaSolaProgresion.empieza
#print axioms CodexBElMaximoEnUnaSolaProgresion.todas
#print axioms CodexBElMaximoEnUnaSolaProgresion.aumenta
#print axioms CodexBElMaximoEnUnaSolaProgresion.largo
#print axioms CodexBElMaximoEnUnaSolaProgresion.copia
#print axioms CodexBElMaximoEnUnaSolaProgresion.dos_clases
#print axioms CodexBElMaximoEnUnaSolaProgresion.permanente
#print axioms CodexBElMaximoEnUnaSolaProgresion.todos
#print axioms CodexBElMaximoEnUnaSolaProgresion.arbitrariamente
