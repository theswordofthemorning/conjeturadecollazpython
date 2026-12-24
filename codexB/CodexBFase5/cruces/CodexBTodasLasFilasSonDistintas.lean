import CodexBLaPosicionDelBitQueCambia

/- Codex B · R526. Si Collatz falla, para cada cantidad fija de prefijos y a toda profundidad suficientemente grande, todos los renglones de respuestas son distintos. Se admite que el observador cambie con la profundidad. -/
namespace CodexBTodasLasFilasSonDistintas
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


def Perfil (P : ℕ → Prop) (d p : ℕ) : Set ℕ := {i | 0 < i ∧ i<2^d ∧ P (2^d*p+i)}

theorem igualdad (h : Perfil P d p=Perfil P d q) (v : 0 < i) (t : i<2^d) :
    P (2^d*p+i) ↔ P (2^d*q+i) := by
  have u : i∈Perfil P d p ↔ i∈Perfil P d q := by rw [h]
  exact ⟨fun g=>(u.mp ⟨v,t,g⟩).2.2,fun g=>(u.mpr ⟨v,t,g⟩).2.2⟩

theorem comun {F : ℕ → ℕ → Prop} (N : ℕ) (f : ∀ i<N, ∃ H, ∀ d≥H, F i d) :
    ∃ H, ∀ d≥H, ∀ i<N, F i d := by
  induction N with
  | zero => exact ⟨0,fun _ _ i h=>by omega⟩
  | succ N ih =>
    obtain ⟨A,t⟩ := ih (fun i h=>f i (by omega))
    obtain ⟨B,v⟩ := f N (by omega)
    refine ⟨max A B,fun d l i h=>?_⟩
    rcases lt_or_eq_of_le (show i≤N by omega) with s|s
    · exact t d (by omega) i s
    exact s.symm ▸ v d (by omega)

theorem todas (g : ¬Collatz) (l : 0<x) (u : 0<m) (a N L : ℕ) :
    ∃ H, ∀ d≥H, ∀ p<N, ∀ q<N, p≠q → ∃ j, 0<j ∧ j+L<2^d ∧
      ∀ i≤L, Separa (color a m x) p q d (j+i) := by
  apply comun N
  intro p _
  apply comun N
  intro q _
  by_cases t : p=q
  · exact ⟨0,fun _ _ h=>(h t).elim⟩
  obtain ⟨H,v⟩ := tramos g l t u a L
  exact ⟨H,fun d b _=>v d b⟩

theorem inyectiva (g : ¬Collatz) (l : 0<x) (u : 0<m) (a N : ℕ) :
    ∃ H, ∀ d≥H, Set.InjOn (Perfil (color a m x) d) (Set.Iio N) := by
  obtain ⟨H,f⟩ := todas g l u a N 0
  refine ⟨H,fun d w=>?_⟩
  intro p pN q qN t
  by_contra h
  obtain ⟨j,v,e,k⟩ := f d w p pN q qN h
  exact k 0 le_rfl (igualdad t v e)

end CodexBTodasLasFilasSonDistintas
#print axioms CodexBTodasLasFilasSonDistintas.igualdad
#print axioms CodexBTodasLasFilasSonDistintas.comun
#print axioms CodexBTodasLasFilasSonDistintas.todas
#print axioms CodexBTodasLasFilasSonDistintas.inyectiva
