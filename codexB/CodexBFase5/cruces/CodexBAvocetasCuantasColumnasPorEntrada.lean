import CodexBAvocetasLibreEnEscalaFinita

/- Codex B · R707 · Avocetas. Para cada valor a la fecha j se cuentan todas las columnas posibles de V con una misma cota uniforme. -/
namespace CodexBAvocetasCuantasColumnasPorEntrada
open Finset
open Salidas (iterar)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasConteoDeUnidades (unidades dos_lados pertenece)
open CodexBAvocetasDosArboles (mas)
open CodexBAvocetasPesosOchentaYUno (alto repite)
attribute [local irreducible] Salidas.T Salidas.iterar

theorem reescala {n a b c d x y : ℕ} (u : a^n*x≤b^n*y) (t : c*b≤a*d) (p : 0<a) :
    c^n*x≤d^n*y := by
  apply Nat.le_of_mul_le_mul_left (c:=a^n) _ (by positivity)
  calc
    _ = c^n*(a^n*x) := by ring
    _ ≤ c^n*(b^n*y) := Nat.mul_le_mul_left _ u
    _ = (c*b)^n*y := by rw [mul_pow,mul_assoc]
    _ ≤ (a*d)^n*y := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left t n)
    _ = _ := by rw [mul_pow,mul_assoc]

theorem precio (j y : ℕ) : 16^j*(unidades true j y).card≤22^j*4 := by
  have g := (repite true y).2.2
  have t : alto true y≤1413*4 := by split at g <;> omega
  have u := reescala (dos_lados true j y).2 (by decide : 16*34≤25*22) (by decide)
  apply Nat.le_of_mul_le_mul_right (c:=1413) _ (by decide)
  rw [mul_assoc,mul_assoc,mul_comm 4 1413]
  exact u.trans (Nat.mul_le_mul_left _ t)

theorem cota {S : Finset ℕ} {j y : ℕ} (b : ∀ i∈S, iterar j (V i)=y) :
    16^j*S.card≤22^j*4 := by
  have t : S.card≤(unidades true j y).card := by
    apply card_le_card_of_injOn V
    · intro i h
      exact (pertenece ..).mpr ⟨(mas ..).mpr (b i h),
        by unfold V CodexBTodasLasClasesEnCadaLinea.linea;omega⟩
    intro i _ r _ g
    unfold V CodexBTodasLasClasesEnCadaLinea.linea at g
    omega
  exact (Nat.mul_le_mul_left _ t).trans (precio j y)

end CodexBAvocetasCuantasColumnasPorEntrada
#print axioms CodexBAvocetasCuantasColumnasPorEntrada.reescala
#print axioms CodexBAvocetasCuantasColumnasPorEntrada.precio
#print axioms CodexBAvocetasCuantasColumnasPorEntrada.cota
