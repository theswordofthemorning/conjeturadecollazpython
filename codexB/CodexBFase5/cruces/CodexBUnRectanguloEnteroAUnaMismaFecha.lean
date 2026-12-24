import CodexBTodaLaMemoriaDelPrefijo

/- Codex B · R528. Bajo cualquier prefijo se pueden colocar varias filas consecutivas de columnas de cualquier ancho. Todos los enteros elegidos llegan al mismo punto con un reloj y un peso comunes. -/
namespace CodexBUnRectanguloEnteroAUnaMismaFecha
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
open CodexBTodasLasFilasSonDistintas (Perfil inyectiva)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Cuadro (m L N j d w y : ℕ) :=
  ∀ i≤N, ∀ t≤L, Trazo d w (m*(j+i)+t) y

theorem alinea (u : 0<m) (e : Ventana (m*r) d z)
    (l : Ventana (m*r) d (z+(m*(N+1)+L)))
    (v : ∀ i≤m*(N+1)+L, Trazo d w (z+i) y) :
    ∃ j, Ventana r d j ∧ Ventana r d (j+N) ∧ Cuadro m L N j d w y := by
  let j := z/m+1
  have f : m*j=m*(z/m)+m := Nat.mul_succ _ _
  have t := Nat.mod_add_div z m
  have o := Nat.mod_lt z u
  have a : 2^d*r≤j := by
    apply Nat.le_of_mul_le_mul_left _ u
    have h := e.1
    rw [show m*(2^d*r)=2^d*(m*r) by ring]
    omega
  have b : j+N<2^d*(r+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=m)
    have g : 2^d*(m*r+1)≤m*(2^d*(r+1)) := by
      rw [show m*(2^d*(r+1))=2^d*(m*r+m) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    have h := l.2.trans_le g
    rw [mul_add]
    rw [Nat.mul_succ m N] at h
    omega
  refine ⟨j,⟨a,by omega⟩,⟨by omega,b⟩,fun i c s p=>?_⟩
  have h := Nat.mul_le_mul_left m c
  rw [mul_add m j]
  obtain ⟨k,rk⟩ := Nat.exists_eq_add_of_le (show z≤m*j+m*i+s by omega)
  rw [rk]
  exact v k (by rw [Nat.mul_succ m N];omega)

theorem cuadro (v : x%3≠0) (u : 0<m) (e : 0<r) (L N K M : ℕ) :
    ∃ k≥K, ∃ w≥M, ∃ H, ∀ d≥H, ∃ j, Ventana r d j ∧ Ventana r d (j+N) ∧
      Cuadro m L N j d w (2^k*x) := by
  obtain ⟨k,l,w,t,H,h⟩ := CodexBTodosLosColoresBajoCadaPrefijo.coloca (Nat.mul_pos u e) v
    (m*(N+1)+L) K M
  refine ⟨k,l,w,t,H,fun d b=>?_⟩
  obtain ⟨z,_,g,f⟩ := h d b
  have a : 2^d*(m*r+1)=2^d*(m*r)+2^d := Nat.mul_succ _ _
  apply alinea (z:=2^d*(m*r)+z) u (by unfold Ventana;omega) (by unfold Ventana;omega)
  intro i s
  rw [add_assoc]
  exact f i s

end CodexBUnRectanguloEnteroAUnaMismaFecha
#print axioms CodexBUnRectanguloEnteroAUnaMismaFecha.alinea
#print axioms CodexBUnRectanguloEnteroAUnaMismaFecha.cuadro
