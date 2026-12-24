import CodexBTodosLosColoresBajoCadaPrefijo

/- Codex B · R510. Toda clase admite bloques con cualquier prefijo en el índice de una progresión, incluidos los índices de las V y los parámetros de las subfamilias. -/
namespace CodexBLosPrefijosDeUnaProgresion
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2350000


theorem ajusta (p : 0<m) (a L : ℕ)
    (l : Ventana (m*r) d z) (g : Ventana (m*r) d (z+(a+m*(L+1))))
    (u : ∀ i≤a+m*(L+1), Identicos x (z+i)) :
    ∃ j, Ventana r d j ∧ Ventana r d (j+L) ∧ ∀ i≤L, color a m x (j+i) := by
  let j := z/m+1
  have v : m*j=m*(z/m)+m := Nat.mul_succ _ _
  have y := Nat.mod_add_div z m
  have f := Nat.mod_lt z p
  have w : 2^d*r≤j := by
    apply Nat.le_of_mul_le_mul_left _ p
    have h := l.1
    rw [show m*(2^d*r)=2^d*(m*r) by ring]
    omega
  have c : j+L<2^d*(r+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=m)
    have t : 2^d*(m*r+1)≤m*(2^d*(r+1)) := by
      rw [show m*(2^d*(r+1))=2^d*(m*r+m) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    have e := g.2.trans_le t
    rw [mul_add]
    rw [Nat.mul_succ] at e
    omega
  refine ⟨j,⟨w,by omega⟩,⟨by omega,c⟩,fun i b=>?_⟩
  have t := Nat.mul_le_mul_left m b
  have e : linea a m (j+i)=a+(m*j+m*i) := by rw [linea,mul_add]
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le (show z≤linea a m (j+i) by omega)
  unfold color
  rw [h]
  exact u k (by rw [Nat.mul_succ m L];omega)

theorem prefijo (l : 0<x) (p : 0<m) (g : 0<r) (a L : ℕ) :
    ∃ H, ∀ d≥H, ∃ j, Ventana r d j ∧ Ventana r d (j+L) ∧ ∀ i≤L, color a m x (j+i) := by
  obtain ⟨H,t⟩ := CodexBTodosLosColoresBajoCadaPrefijo.clase (Nat.mul_pos p g) l (a+m*(L+1))
  refine ⟨H,fun d v=>?_⟩
  obtain ⟨z,f,b,u⟩ := t d v
  exact ajusta p a L f b u

theorem uves (l : 0<x) (g : 0<r) (L : ℕ) :
    ∃ H, ∀ d≥H, ∃ j, Ventana r d j ∧ Ventana r d (j+L) ∧
      ∀ i≤L, Identicos x (pico (j+i)) := by
  simpa only [color,linea,pico,add_comm 8] using prefijo l (by decide : 0<18) g 8 L

end CodexBLosPrefijosDeUnaProgresion
#print axioms CodexBLosPrefijosDeUnaProgresion.ajusta
#print axioms CodexBLosPrefijosDeUnaProgresion.prefijo
#print axioms CodexBLosPrefijosDeUnaProgresion.uves
