import CodexBAvocetasLaDinamicaDeLosIndices

/- Codex B · R956 · Avocetas. La señal de visitar y rompe exactamente la flecha que sale de y si y es distinto de 1 y alcanza 1. -/
namespace CodexBAvocetasUnaUnicaFlechaRota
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
theorem suma (x m n : ℕ) : aplica (m+n) x=aplica n (aplica m x) := by
  induction m generalizing x with
  | zero => rw [zero_add,aplica]
  | succ m ih => rw [Nat.succ_add,aplica,ih,aplica]

theorem transita (a : Visita x y) (b : Visita y z) : Visita x z := by
  obtain ⟨i,e⟩ := a
  obtain ⟨j,t⟩ := b
  exact ⟨i+j,by rw [suma,e,t]⟩

theorem uno (k : ℕ) : aplica k 1=1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [aplica,fija,ih]

theorem sale (a : y≠1) (b : Visita y 1) : ¬Visita (H y) y := by
  rintro ⟨k,e⟩
  obtain ⟨j,t⟩ := b
  have repite (m : ℕ) : aplica (m*(k+1)) y=y := by
    induction m with
    | zero => rw [zero_mul,aplica]
    | succ m ih => rw [Nat.succ_mul,suma,ih,aplica];exact e
  have p := repite j
  rw [Nat.mul_succ,add_comm,suma,t,uno] at p
  exact a p.symm

theorem unica (a : y≠1) (b : Visita y 1) (x : ℕ) :
    senal y x≠senal y (H x) ↔ x=y := by
  constructor
  · exact fun d=>Classical.byContradiction fun q=>d (excepto q)
  rintro rfl d
  exact sale a b ((lectura ..).mp (d.symm.trans (si_misma _)))

end CodexBAvocetasUnaUnicaFlechaRota
#print axioms CodexBAvocetasUnaUnicaFlechaRota.suma
#print axioms CodexBAvocetasUnaUnicaFlechaRota.transita
#print axioms CodexBAvocetasUnaUnicaFlechaRota.uno
#print axioms CodexBAvocetasUnaUnicaFlechaRota.sale
#print axioms CodexBAvocetasUnaUnicaFlechaRota.unica
