import CodexBAvocetasPesosEnUnaBandaDeSesentaYCuatro

/- Codex B · R849 · Avocetas. El certificado se prolonga a todo y. El estado 64 da cero y el estado 16 da al menos un tercio de la cota en cada unidad. -/
namespace CodexBAvocetasLosTresLevantamientosDeCadaResto
open Finset
open Salidas (iterar T)
open Reinicios (peso)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasCuentaDeUnaFibra
open CodexBAvocetasPesosEnUnaBandaDeSesentaYCuatro
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso grupo paquetes
variable {s v h j w t k y : ℕ}

theorem alturas (y : ℕ) : Valida y := by
  have h := todas (y%729) (by omega)
  have a (s : ℕ) : valor s (y%729)=valor s y := by
    unfold valor fila
    rw [show y%729%243=y%243 by omega]
  have b (s : ℕ) : valor s (2*(y%729))=valor s (2*y) := by
    unfold valor fila
    rw [show 2*(y%729)%243=2*y%243 by omega]
  have c (s : ℕ) : izquierda s (y%729)=izquierda s y := by
    unfold izquierda
    rw [show y%729%3=y%3 by omega]
    split
    · unfold valor fila
      rw [show ((2*(y%729)-1)/3)%243=((2*y-1)/3)%243 by omega]
    rfl
  simpa only [Valida,a,b,c,show y%729%3=y%3 by omega] using h

theorem cero (h : 64≤s) (y : ℕ) : valor s y=0 := by
  simp [valor,digito,show ¬s<64 by omega]

theorem maximo (s y : ℕ) : valor s y≤4095 := by
  unfold valor digito
  split <;> omega

theorem inicio (u : y%3≠0) : 4095≤3*valor 16 y := by
  have h := (alturas y).1 u
  omega

theorem multiplo (u : y%3=0) (s : ℕ) : valor s y=0 := by
  have h : ∀ x<243, x%3=0 → fila x=0 := by unfold fila;decide +kernel
  have a : fila y=0 := by
    have b := h (y%243) (by omega) (by omega)
    simpa only [fila, Nat.mod_mod] using b
  simp [valor,a,digito]

end CodexBAvocetasLosTresLevantamientosDeCadaResto
#print axioms CodexBAvocetasLosTresLevantamientosDeCadaResto.alturas
#print axioms CodexBAvocetasLosTresLevantamientosDeCadaResto.cero
#print axioms CodexBAvocetasLosTresLevantamientosDeCadaResto.maximo
#print axioms CodexBAvocetasLosTresLevantamientosDeCadaResto.inicio
#print axioms CodexBAvocetasLosTresLevantamientosDeCadaResto.multiplo
