import CodexBUnAcuerdoPorCadaTramo

/- Codex B · R525. Si Collatz falla, para cada prefijo y toda posición suficientemente alta del bit, dos índices que difieren sólo en ese bit se separan. Un solo bloque permite todas las terminaciones de una longitud prescrita. -/
namespace CodexBLaPosicionDelBitQueCambia
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm LlegaA1 llega_a_1_iff Collatz)
open CodexBLaFilaDeLosDieciocho (pico Acierta)
open CodexBTodasLasClasesEnCadaLinea (linea color positiva)
open CodexBUnSoloColorQueSeProlongue (todos)
open CodexBTrazo (Trazo)
open CodexBCopiasEnProgresion (quita)
open CodexBUnaFranjaParaTodosLosPrefijos (Ventana Franja franjas cabe levanta)
open CodexBDosPotenciasCasiIguales (cerca)
open CodexBAUnaHoraTodosLosDestinos (prepara)
open CodexBUnSufijoBinarioEsUnSufijoTernario (borra escribe)
open CodexBLaMismaPreguntaEnDosBases (Binarios Ternarios guarda observa simetria)
open CodexBLaIgualdadPasaATodasLasEscalasMixtas (Escala producto par)
open CodexBDosPeriodosEnElMismoIntervalo (Periodo junta)
open CodexBLasCuatroEscalasDelPuente (marco variable_grande longitud)
open CodexBLaDiferenciaPersisteConPesoFijo (Distingue franja)
open CodexBDosPrefijosEnCualquierProgresion (Separa tramos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Corte (P : ℕ → Prop) (r d b : ℕ) := ∃ j, 0<j ∧ 2^b*(j+1)≤2^d ∧
  ∀ s<2^b, ¬(P (2^(d+1)*r+(2^b*j+s)) ↔ P (2^(d+1)*r+(2^b*j+s)+2^d))

theorem alinea (h : t+2*2^b<2^d) :
    ∃ j, 0<j ∧ 2^b*(j+1)≤2^d ∧ ∀ s<2^b, ∃ i≤2*2^b, 2^b*j+s=t+i := by
  let j := t/2^b+1
  have m := Nat.mod_add_div t (2^b)
  have l := Nat.mod_lt t (show 0<2^b by positivity)
  have r : 2^b*j=2^b*(t/2^b)+2^b := Nat.mul_succ _ _
  refine ⟨j,Nat.succ_pos _,by rw [Nat.mul_succ];omega,fun s v=>?_⟩
  exact ⟨2^b*j+s-t,by omega,by omega⟩

theorem todos_los_bits (g : ¬Collatz) (l : 0<x) (u : 0<m) (a r b : ℕ) :
    ∃ H, ∀ d≥H, Corte (color a m x) r d b := by
  obtain ⟨H,t⟩ := tramos g l (by omega : 2*r≠2*r+1) u a (2*2^b)
  refine ⟨H,fun d z=>?_⟩
  obtain ⟨v,_,e,f⟩ := t d z
  obtain ⟨j,o,w,c⟩ := alinea e
  refine ⟨j,o,w,fun s b'=>?_⟩
  obtain ⟨i,h,p⟩ := c s b'
  have b1 : 2^d*(2*r)+(v+i)=2^(d+1)*r+(2^b*j+s) := by rw [p,pow_succ,mul_assoc]
  have b2 : 2^d*(2*r+1)+(v+i)=2^(d+1)*r+(2^b*j+s)+2^d := by rw [p,pow_succ];ring
  have t := f i h
  unfold Separa at t
  rwa [b1,b2] at t

theorem exacto (h : Corte P r d b) (l : s<2^b) :
    ∃ n, Ventana r (d+1) n ∧ Ventana r (d+1) (n+2^d) ∧
      n%2^(d+1)<2^d ∧ n%2^b=s ∧ (n+2^d)%2^b=s ∧ ¬(P n ↔ P (n+2^d)) := by
  obtain ⟨j,t,w,f⟩ := h
  rw [Nat.mul_succ] at w
  have g : b≤d := by
    by_contra! v
    have := Nat.pow_lt_pow_right (by decide : 1<2) v
    omega
  have y := Nat.pow_dvd_pow 2 g
  have v := Nat.pow_dvd_pow 2 (show b≤d+1 by omega)
  have m : 2^b*j+s<2^d := by omega
  have q : 2^b*j+s<2^(d+1) := m.trans (Nat.pow_lt_pow_right (by decide) (by omega))
  have c : (2^(d+1)*r+(2^b*j+s))%2^b=s := by
    rw [←add_assoc, Nat.add_mod, Nat.mod_eq_zero_of_dvd
      (dvd_add (dvd_mul_of_dvd_left v r) (dvd_mul_right _ j)),zero_add,Nat.mod_mod,Nat.mod_eq_of_lt l]
  refine ⟨_,?_,?_,?_,c,?_,f s l⟩
  · unfold Ventana;rw [Nat.mul_succ];omega
  · unfold Ventana;rw [Nat.mul_succ,pow_succ];omega
  · rw [add_comm (2^(d+1)*r),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt q]
    exact m
  rw [Nat.add_mod,c,Nat.mod_eq_zero_of_dvd y,add_zero,Nat.mod_eq_of_lt l]

end CodexBLaPosicionDelBitQueCambia
#print axioms CodexBLaPosicionDelBitQueCambia.alinea
#print axioms CodexBLaPosicionDelBitQueCambia.todos_los_bits
#print axioms CodexBLaPosicionDelBitQueCambia.exacto
