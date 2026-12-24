import CodexBTodasLasFilasSonDistintas

/- Codex B · R527. Basta ahorrar un solo estado sobre un conjunto fijo de prefijos en profundidades no acotadas para deducir Collatz. El método de lectura puede depender de la profundidad. -/
namespace CodexBTodaLaMemoriaDelPrefijo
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


def Lee (P : ℕ → Prop) (N d : ℕ) (f : ℕ → ℕ) :=
  ∀ p<N, ∀ q<N, f p=f q → ∀ i, 0 < i → i<2^d → (P (2^d*p+i) ↔ P (2^d*q+i))

def Ahorra (P : ℕ → Prop) (N : ℕ) :=
  ∀ H, ∃ d≥H, ∃ f : ℕ → ℕ, Lee P N d f ∧ ((range N).image f).card<N

theorem perfil {f : ℕ → ℕ} (h : Lee P N d f) (u : p<N) (v : q<N) (w : f p=f q) :
    Perfil P d p=Perfil P d q := by
  ext i
  exact ⟨fun t=>⟨t.1,t.2.1,(h p u q v w i t.1 t.2.1).mp t.2.2⟩,
    fun t=>⟨t.1,t.2.1,(h p u q v w i t.1 t.2.1).mpr t.2.2⟩⟩

theorem necesidad (g : ¬Collatz) (l : 0<x) (u : 0<m) (a N : ℕ) :
    ∃ H, ∀ d≥H, ∀ f : ℕ → ℕ, Lee (color a m x) N d f →
      ((range N).image f).card=N := by
  obtain ⟨H,t⟩ := inyectiva g l u a N
  refine ⟨H,fun d w f y=>?_⟩
  have e : Set.InjOn f (range N) := by
    intro p b q c s
    have m1 := mem_range.mp b
    have m2 := mem_range.mp c
    exact t d w m1 m2 (perfil y m1 m2 s)
  rw [card_image_of_injOn e,card_range]

theorem memoria (l : 0<x) (u : 0<m) (h : 1<N) (a : ℕ) :
    Collatz ↔ Ahorra (color a m x) N := by
  constructor
  · intro g H
    refine ⟨H,le_rfl,fun _=>0,?_,?_⟩
    · intro p _ q _ _ i y _
      unfold color linea
      apply iff_of_true <;> apply todos g l <;> positivity
    apply lt_of_le_of_lt _ h
    exact card_le_one.mpr (by simp [mem_image])
  intro t
  by_contra g
  obtain ⟨H,b⟩ := necesidad g l u a N
  obtain ⟨d,w,f,y,c⟩ := t H
  exact (b d w f y).not_lt c

end CodexBTodaLaMemoriaDelPrefijo
#print axioms CodexBTodaLaMemoriaDelPrefijo.perfil
#print axioms CodexBTodaLaMemoriaDelPrefijo.necesidad
#print axioms CodexBTodaLaMemoriaDelPrefijo.memoria
