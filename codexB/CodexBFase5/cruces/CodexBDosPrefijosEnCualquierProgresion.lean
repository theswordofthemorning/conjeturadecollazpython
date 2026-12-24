import CodexBLaDiferenciaPersisteConPesoFijo

/- Codex B · R523. La separación por tramos de sufijos comunes se mantiene al leer los índices de cualquier progresión de paso positivo. -/
namespace CodexBDosPrefijosEnCualquierProgresion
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Separa (P : ℕ → Prop) (p q d i : ℕ) := ¬(P (2^d*p+i) ↔ P (2^d*q+i))

theorem recorta (u : 0<m) (l : t+(a+m*(L+1))<2^d) :
    ∃ j, 0<j ∧ j+L<2^d ∧ ∀ i≤L, ∃ k≤a+m*(L+1), a+m*(j+i)=t+k := by
  let j := t/m+1
  have v : m*j=m*(t/m)+m := Nat.mul_succ _ _
  have h := Nat.mod_add_div t m
  have s := Nat.mod_lt t u
  have b : j+L≤m*j+m*L := by
    rw [←mul_add]
    exact Nat.le_mul_of_pos_left _ u
  rw [Nat.mul_succ m L] at l
  refine ⟨j,Nat.succ_pos _,by omega,fun i z=>?_⟩
  have c := Nat.mul_le_mul_left m z
  rw [Nat.mul_succ m L,mul_add m j]
  exact ⟨a+(m*j+m*i)-t,by omega,by omega⟩

theorem traduce (a m p d i : ℕ) :
    linea a m (2^d*p+i)=2^d*(m*p)+(a+m*i) := by unfold linea;ring

theorem tramos (g : ¬Collatz) (l : 0<x) (b : p≠q) (u : 0<m) (a L : ℕ) :
    ∃ H, ∀ d≥H, ∃ j, 0<j ∧ j+L<2^d ∧ ∀ i≤L, Separa (color a m x) p q d (j+i) := by
  have e : m*p≠m*q := fun w=>b (Nat.eq_of_mul_eq_mul_left u w)
  obtain ⟨H,f⟩ := franja g l e (a+m*(L+1))
  refine ⟨H,fun d h=>?_⟩
  obtain ⟨t,_,v,c⟩ := f d h
  obtain ⟨j,o,y,r⟩ := recorta u v
  refine ⟨j,o,y,fun i s=>?_⟩
  obtain ⟨k,z,w⟩ := r i s
  unfold Separa color
  rw [traduce,traduce,w]
  exact c k z

theorem alto (g : ¬Collatz) (l : 0<x) (b : p≠q) (u : 0<m) (a : ℕ) :
    ∃ H, ∀ d≥H, ∃ i, 0 < i ∧ i<2^d ∧ Separa (color a m x) p q d i := by
  obtain ⟨H,f⟩ := tramos g l b u a 0
  refine ⟨H,fun d v=>?_⟩
  obtain ⟨i,o,h,e⟩ := f d v
  exact ⟨i,o,h,e 0 le_rfl⟩

end CodexBDosPrefijosEnCualquierProgresion
#print axioms CodexBDosPrefijosEnCualquierProgresion.recorta
#print axioms CodexBDosPrefijosEnCualquierProgresion.traduce
#print axioms CodexBDosPrefijosEnCualquierProgresion.tramos
#print axioms CodexBDosPrefijosEnCualquierProgresion.alto
