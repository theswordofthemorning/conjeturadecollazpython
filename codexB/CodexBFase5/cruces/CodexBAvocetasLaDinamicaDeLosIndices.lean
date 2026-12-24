import CodexBAvocetasTodasLasFlechas

/- Codex B · R955 · Avocetas. Collatz se cumple si y sólo si todo índice positivo alcanza el fijo 1 bajo el único mapa de las siete leyes. -/
namespace CodexBAvocetasLaDinamicaDeLosIndices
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

def aplica : ℕ → ℕ → ℕ
| 0, x => x
| k+1, x => aplica k (H x)

def Visita (x y : ℕ) := ∃ k, aplica k x=y

noncomputable def senal (y : ℕ) : Fila := by
  classical
  exact fun x=>decide (Visita x y)

theorem lectura (x y : ℕ) : senal y x=true ↔ Visita x y := by
  simp [senal]

theorem si_misma (x : ℕ) : senal x x=true :=
  (lectura ..).mpr ⟨0,rfl⟩

theorem excepto (a : x≠y) : senal y x=senal y (H x) := by
  rw [Bool.eq_iff_iff,lectura,lectura]
  constructor
  · rintro ⟨k,h⟩
    cases k with
    | zero => exact (a h).elim
    | succ k => exact ⟨k,h⟩
  rintro ⟨k,h⟩
  exact ⟨k+1,h⟩

theorem llegada : Siete (senal 1) := by
  apply (siete _).mpr
  intro x
  by_cases h : x=1
  · rw [h,fija]
  exact excepto h

theorem via (s : Siete g) (k x : ℕ) : g x=g (aplica k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact (flecha s x).trans (ih _)

theorem indice : Collatz ↔ ∀ x, 0<x → Visita x 1 := by
  rw [criterio]
  constructor
  · intro p x t
    exact (lectura ..).mp ((p _ llegada x t).trans (si_misma 1))
  intro p g s x t
  obtain ⟨k,e⟩ := p x t
  rw [via s k x,e]

end CodexBAvocetasLaDinamicaDeLosIndices
#print axioms CodexBAvocetasLaDinamicaDeLosIndices.lectura
#print axioms CodexBAvocetasLaDinamicaDeLosIndices.si_misma
#print axioms CodexBAvocetasLaDinamicaDeLosIndices.excepto
#print axioms CodexBAvocetasLaDinamicaDeLosIndices.llegada
#print axioms CodexBAvocetasLaDinamicaDeLosIndices.via
#print axioms CodexBAvocetasLaDinamicaDeLosIndices.indice
