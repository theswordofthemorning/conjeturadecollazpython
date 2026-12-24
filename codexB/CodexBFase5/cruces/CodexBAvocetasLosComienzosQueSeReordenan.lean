import CodexBAvocetasLosDosExtremosDeUnaFirma

/- Codex B · R1004 · Avocetas. Cinco reglas para convertir una firma en favorable sin cambiar su altura, peso ni llegada. -/
namespace CodexBAvocetasLosComienzosQueSeReordenan
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasElPrimerParAntesDeUnImpar (Inicio Favorable Buena alarga inicio conserva rompe todos)
open CodexBAvocetasLosDosExtremosDeUnaFirma (U V fin mitad par non extiende divide cambia vacia llena inicial)

theorem vuelve : Paso 1 (V 1) 0 (U 1) := by rw [par];decide

theorem solo (k : ℕ) : Buena (2*k+2) 1 (U 1) := by
  induction k with
  | zero => exact inicial (w:=0) (by rw [non];decide)
  | succ k ih =>
    rw [show 2*(k+1)+2=2*k+2+1+1 by omega]
    exact conserva (conserva ih (divide 1)) vuelve

theorem fila (v : 1≤w) (k : ℕ) : Buena (w+2*k+1) w (U w) := by
  induction w, v using Nat.le_induction with
  | base => rw [show 1+2*k+1=2*k+2 by omega]; exact solo k
  | succ n _ ih =>
    rw [show n+1+2*k+1=n+2*k+1+1 by omega]
    exact conserva ih (extiende n)

theorem intermedio (v : 2≤w) (p : Paso w (V w) 0 z) (k : ℕ) :
    Buena (w+2*k+2) w z := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w≠0)
  rw [show w.succ+2*k+2=w+2*k+1+1+1 by omega]
  exact conserva (conserva (fila (w:=w) (by omega) k) (divide w)) ((cambia ..).mp p)

theorem siguiente (v : 1≤w) (p : Paso w (V w) 1 z) (k : ℕ) :
    Buena (w+2*k+2) (w+1) z := by
  cases k with
  | zero => exact inicial p
  | succ k =>
    rw [show w+2*(k+1)+2=w+1+2*k+1+1+1 by omega]
    have h := conserva (fila (w:=w+1) (by omega) k) (divide (w+1))
    have t := conserva h ((cambia ..).mpr p)
    exact t

theorem seis (k : ℕ) : Buena (2*k+8) 2 (U 2) := by
  have h := conserva (solo k) (divide 1)
  have m : Paso 1 (V 1) 1 2 := by rw [non];decide
  have l := conserva h m
  have l₁ := conserva l (show Paso 2 2 0 1 by rw [par];decide)
  have l₂ := conserva l₁ (show Paso 2 1 0 5 by rw [par];decide)
  have l₃ := conserva l₂ (show Paso 2 5 0 7 by rw [par];decide)
  exact conserva l₃ (show Paso 2 7 0 (U 2) by rw [par];decide)

end CodexBAvocetasLosComienzosQueSeReordenan
#print axioms CodexBAvocetasLosComienzosQueSeReordenan.vuelve
#print axioms CodexBAvocetasLosComienzosQueSeReordenan.solo
#print axioms CodexBAvocetasLosComienzosQueSeReordenan.fila
#print axioms CodexBAvocetasLosComienzosQueSeReordenan.intermedio
#print axioms CodexBAvocetasLosComienzosQueSeReordenan.siguiente
#print axioms CodexBAvocetasLosComienzosQueSeReordenan.seis
