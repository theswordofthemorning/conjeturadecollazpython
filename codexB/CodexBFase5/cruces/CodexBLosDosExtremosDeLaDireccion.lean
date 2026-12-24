import CodexBLosPrefijosDeUnaProgresion

/- Codex B · R511. Se pueden prescribir simultáneamente el prefijo, el resto inicial y cuántas posiciones consecutivas son de una clase dada, a todas las profundidades suficientemente grandes. -/
namespace CodexBLosDosExtremosDeLaDireccion
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBEncuentroDieciseis (viajero grande)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm LlegaA1 llega_a_1_iff Collatz)
open CodexBLaFilaDeLosDieciocho (pico Acierta Desde)
open CodexBHayTramosLimpiosDeCualquierLargo (Tramo)
open CodexBFilasEnteras (cada)
open CodexBHojaFija (claseDe)
open CodexBSincronia (Coinciden)
open CodexBTodasLasClasesEnCadaLinea (linea color bloque tramo cualquiera positiva)
open CodexBUnSoloColorQueSeProlongue (todos extiende incompatible despues)
open CodexBElPuenteEntreTresUves (vertice visible)
open CodexBTrazo (Trazo)
open CodexBTamanoSocio (limites)
open CodexBDosPotenciasCasiIguales (cerca)
open CodexBElPrimerCruceDeLaEscala (cruza)
open CodexBCualquierCocienteEntero (cociente)
open CodexBCopiasEnProgresion (quita)
open CodexBUnaFranjaParaTodosLosPrefijos (Ventana Franja franjas)
open CodexBLosPrefijosDeUnaProgresion (prefijo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2350000


theorem intermedia (p : Ventana r d i) (q : Ventana r d j) (l : i≤k) (v : k≤j) :
    Ventana r d k := ⟨p.1.trans l,v.trans_lt q.2⟩

theorem resto (p : 0<M) (s j : ℕ) : ∃ u<M, (j+u)%M=s%M := by
  refine ⟨(s%M + M - j%M)%M,Nat.mod_lt _ p,?_⟩
  rw [Nat.add_mod_mod,←Nat.mod_add_mod]
  have f : j%M+(s%M+M-j%M)=s%M+M := by have := Nat.mod_lt j p;omega
  rw [f,Nat.add_mod_right,Nat.mod_mod]

theorem ambos (l : 0<x) (p : 0<m) (g : 0<r) (q : 0<M) (a L : ℕ) :
    ∃ H, ∀ d≥H, ∀ s, ∃ j, Ventana r d j ∧ Ventana r d (j+L) ∧ j%M=s%M ∧
      ∀ i≤L, color a m x (j+i) := by
  obtain ⟨H,f⟩ := prefijo l p g a (M+L)
  refine ⟨H,fun d b s=>?_⟩
  obtain ⟨j,h,e,u⟩ := f d b
  obtain ⟨k,w,t⟩ := resto q s j
  refine ⟨j+k,intermedia h e (by omega) (by omega),intermedia h e (by omega) (by omega),t,?_⟩
  intro i v
  rw [add_assoc]
  exact u _ (by omega)

theorem coinciden (l : 0<x) (u : 0<y) (p : 0<m) (g : 0<r) (q : 0<M) (a L : ℕ) :
    ∃ H, ∀ d≥H, ∀ s, ∃ i j, Ventana r d i ∧ Ventana r d j ∧
      i%M=s%M ∧ j%M=s%M ∧ ∀ k≤L, color a m x (i+k) ∧ color a m y (j+k) := by
  obtain ⟨A,f⟩ := ambos l p g q a L
  obtain ⟨B,v⟩ := ambos u p g q a L
  refine ⟨max A B,fun d h s=>?_⟩
  obtain ⟨i,c,_,e,z⟩ := f d (by omega) s
  obtain ⟨j,b,_,o,t⟩ := v d (by omega) s
  exact ⟨i,j,c,b,e,o,fun k w=>⟨z k w,t k w⟩⟩

end CodexBLosDosExtremosDeLaDireccion
#print axioms CodexBLosDosExtremosDeLaDireccion.intermedia
#print axioms CodexBLosDosExtremosDeLaDireccion.resto
#print axioms CodexBLosDosExtremosDeLaDireccion.ambos
#print axioms CodexBLosDosExtremosDeLaDireccion.coinciden
