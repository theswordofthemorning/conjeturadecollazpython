import CodexBDosPrefijosEnCualquierProgresion

/- Codex B · R524. Para deducir Collatz bastaría un par de prefijos con una coincidencia de clase en cada tramo de tamaño fijo de las continuaciones. Se admite una sucesión arbitraria de profundidades no acotada. -/
namespace CodexBUnAcuerdoPorCadaTramo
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


def Acuerdos (P : ℕ → Prop) (p q L : ℕ) :=
  ∀ H, ∃ d≥H, ∀ j, 0<j → j+L<2^d → ∃ i≤L,
    (P (2^d*p+(j+i)) ↔ P (2^d*q+(j+i)))

def Parejas (a m p q L : ℕ) :=
  ∀ H, ∃ d≥H, ∀ j, 0<j → j+L<2^d → ∃ i≤L,
    Identicos (linea a m (2^d*p+(j+i))) (linea a m (2^d*q+(j+i)))

theorem transmite (g : Parejas a m p q L) (x : ℕ) : Acuerdos (color a m x) p q L := by
  intro H
  obtain ⟨d,t,v⟩ := g H
  refine ⟨d,t,fun j h u=>?_⟩
  obtain ⟨i,w,e⟩ := v j h u
  exact ⟨i,w,fun o=>identicos_trans o e,fun o=>identicos_trans o (identicos_symm e)⟩

theorem ciertos (g : Collatz) (u : 0<m) (a p q L : ℕ) : Parejas a m p q L := by
  intro H
  refine ⟨H,le_rfl,fun j h _=>⟨0,by omega,?_⟩⟩
  apply todos g <;> unfold linea <;> positivity

theorem rigidez (l : 0<x) (b : p≠q) (u : 0<m) (a L : ℕ) :
    Collatz ↔ Acuerdos (color a m x) p q L := by
  refine ⟨fun g=>transmite (ciertos g u a p q L) x,fun h=>?_⟩
  by_contra g
  obtain ⟨H,f⟩ := tramos g l b u a L
  obtain ⟨d,t,c⟩ := h H
  obtain ⟨j,v,e,z⟩ := f d t
  obtain ⟨i,w,y⟩ := c j v e
  exact z i w y

theorem pares (b : p≠q) (u : 0<m) (a L : ℕ) :
    Collatz ↔ Parejas a m p q L := by
  exact ⟨fun f=>ciertos f u a p q L,fun h=>
    (rigidez (by decide : 0<1) b u a L).mpr (transmite h 1)⟩

theorem uno (u : 0<m) (a : ℕ) : Collatz ↔ ∃ p q L, p≠q ∧ Parejas a m p q L := by
  refine ⟨fun f=>⟨1,2,0,by decide,ciertos f u a 1 2 0⟩,?_⟩
  rintro ⟨p,q,L,b,c⟩
  exact (pares b u a L).mpr c

end CodexBUnAcuerdoPorCadaTramo
#print axioms CodexBUnAcuerdoPorCadaTramo.transmite
#print axioms CodexBUnAcuerdoPorCadaTramo.ciertos
#print axioms CodexBUnAcuerdoPorCadaTramo.rigidez
#print axioms CodexBUnAcuerdoPorCadaTramo.pares
#print axioms CodexBUnAcuerdoPorCadaTramo.uno
