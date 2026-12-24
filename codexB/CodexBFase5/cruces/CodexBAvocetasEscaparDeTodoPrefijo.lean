import CodexBAvocetasUnaUnicaFlechaRota

/- Codex B · R957 · Avocetas. Sin presuponer Collatz, las flechas que llegan a 1 desde cualquier prefijo fijo tienen un máximo. Cortar más alto deja dicho prefijo sin señal. -/
namespace CodexBAvocetasEscaparDeTodoPrefijo
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasLasSeisEntradasImpares (Siete todas)
open CodexBAvocetasSieteLeyesExactas (exactas)
open CodexBAvocetasUnaFilaConDosEscalas (h primera intervalo)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (clase)
open IgualdadIdentitaria (Collatz llega_a_1_iff)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b n m r k t : ℕ} {f g : Fila}
open CodexBAvocetasUnMapaDeSieteRamas (H fija positiva flecha criterio)
open CodexBAvocetasTodasLasFlechas (siete rama0 rama1 rama2 rama3 rama4 rama5 rama6 rama7)
open CodexBAvocetasLaDinamicaDeLosIndices (aplica Visita senal lectura si_misma excepto via)
open CodexBAvocetasUnaUnicaFlechaRota (suma transita uno unica)
theorem limitada (h : aplica k x=1) : ∃ M, ∀ y, Visita x y → y≤M := by
  induction k generalizing x with
  | zero =>
    change x=1 at h
    subst x
    refine ⟨1,?_⟩
    rintro y ⟨i,e⟩
    rw [←e,uno]
  | succ k ih =>
    obtain ⟨M,t⟩ := ih (x:=H x) h
    refine ⟨M+x,?_⟩
    rintro y ⟨i,e⟩
    cases i with
    | zero => change x=y at e;omega
    | succ i => exact (t y ⟨i,e⟩).trans (by omega)

theorem acota (x : ℕ) : ∃ M, ∀ y, Visita y 1 → Visita x y → y≤M := by
  by_cases t : Visita x 1
  · obtain ⟨k,a⟩ := t
    obtain ⟨M,h⟩ := limitada a
    exact ⟨M,fun y _=>h y⟩
  exact ⟨0,fun _ a b=>(t (transita b a)).elim⟩

theorem umbral (n : ℕ) : ∃ M≥n+1, ∀ y>M, Visita y 1 →
    ∀ x≤n, senal y x=false := by
  suffices s : ∃ M, ∀ x≤n, ∀ y, Visita y 1 → Visita x y → y≤M by
    obtain ⟨M,t⟩ := s
    refine ⟨M+n+1,by omega,?_⟩
    intro y e v x c
    have a : ¬Visita x y := fun h=>by have := t _ c _ v h;omega
    exact Bool.eq_false_iff.mpr (fun p=>a ((lectura ..).mp p))
  induction n with
  | zero =>
    obtain ⟨M,t⟩ := acota 0
    exact ⟨M,fun x h=>by rw [show x=0 by omega];exact t⟩
  | succ n ih =>
    obtain ⟨M,t⟩ := ih
    obtain ⟨N,r⟩ := acota (n+1)
    refine ⟨M+N,?_⟩
    intro x c y v e
    by_cases z : x=n+1
    · subst x;exact (r y v e).trans (by omega)
    exact (t x (by omega) y v e).trans (by omega)

def Corte (n y : ℕ) := n<y ∧ Visita y 1 ∧ (∀ x≤n, senal y x=false) ∧
  (∀ x, senal y x≠senal y (H x) ↔ x=y)

end CodexBAvocetasEscaparDeTodoPrefijo
#print axioms CodexBAvocetasEscaparDeTodoPrefijo.limitada
#print axioms CodexBAvocetasEscaparDeTodoPrefijo.acota
#print axioms CodexBAvocetasEscaparDeTodoPrefijo.umbral
