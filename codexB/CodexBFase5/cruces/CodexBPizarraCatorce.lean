import CodexBPrecioDeLectura

/- Codex B · Ejemplo de tres viajeros. Los dos índices libres
   de los extremos dan exactamente la misma subfamilia con las
   dos escrituras. La fila del medio queda también fijada. -/
namespace CodexBPizarraCatorce
open Salidas Reinicios CodexBArranque CodexBTextoDeUves CodexBFilasDeLectura
open CodexBDosExcepciones CodexBNudoCorto CodexBUnionCorta Pieza
open CodexBCorteCatorce CodexBIntermedioNecesario
set_option maxRecDepth 58000
set_option maxHeartbeats 100000000

def larga := [dos 426543 485467]
def corta := [una 426543 232063, una 232063 485467]

theorem abre : lista larga=corta := by decide +kernel
theorem ejemplo : Nudo 426543 485467 54690351 78932059 := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨iterar 16 54690351/4096,?_⟩,?_⟩ <;>
    (try unfold Padre) <;> decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes
set_option maxHeartbeats 900000
theorem formula (i j : ℕ) :
    lee corta (P 426543 i) (P 485467 j) ↔
    ∃ n, i=92+268435456*n ∧ j=133+387420489*n := by
  rw [←abre,conserva]
  have e : lee larga 54690351 78932059 := (simple _ _ _).mpr ejemplo
  obtain ⟨u,h,v,k,g⟩ := filas (by simp [larga]) e
  have a : total larga=18 := by
    rw [larga,total,precio,CodexBNudoCorto.h,total];decide +kernel
  rw [a] at k g
  change u < 268435456 at h
  change ∀ i j, lee larga (P 426543 i) (P 485467 j) ↔
    ∃ n, i=u+268435456*n ∧ j=v+387420489*n at g
  obtain ⟨n,l,b⟩ := (g 92 133).mp e
  rw [show u=92 by omega,show v=133 by omega] at g
  exact g _ _

theorem tres (n : ℕ) :
    Cita 426543 232063 14 (P 426543 (92+268435456*n)) (P 232063 (111+322486272*n)) ∧
    Cita 232063 485467 14 (P 232063 (111+322486272*n)) (P 485467 (133+387420489*n)) := by
  have h := (formula _ _).mpr ⟨n,rfl,rfl⟩
  rw [corta,lee,enlace] at h
  obtain ⟨y,t,p⟩ := h
  have g := (alzar 14 54690351 (589824*16384*n)).1
  rw [show peso 14 54690351=10 by decide +kernel,
    show iterar 14 54690351=197107582 by decide +kernel,
    show 54690351+2^14*(589824*16384*n)=P 426543 (92+268435456*n) by rw [P];ring,
    t.2.2,CodexBUltimoBrazo.V] at g
  have l : y=P 232063 (111+322486272*n) := by rw [P];omega
  rw [←l]
  exact ⟨t,(simple _ _ _).mp p⟩

end CodexBPizarraCatorce
#print axioms CodexBPizarraCatorce.ejemplo
#print axioms CodexBPizarraCatorce.formula
#print axioms CodexBPizarraCatorce.tres
