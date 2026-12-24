import CodexBAvocetasNingunaSemillaSobra

/- Codex B · R807 · Avocetas. La columna de índice 11767897353 da un emparejamiento fuera de las 110 semillas en profundidad 70. La misma columna vuelve con otras parejas en profundidad 73. -/
namespace CodexBAvocetasLaCuartaEnSetenta
open Salidas (iterar T)
open CodexBAvocetasFilaDeUves (N V)
open CodexBAvocetasLaClasificacionYUnaCuarta (Empareja Cuarta)
open CodexBAvocetasLasTresFormasEnLaV (Formas)
open CodexBAvocetasLaCuartaSeRepite (repite)
open CodexBAvocetasLasCientoDiezSemillas (Generada exacta)
open CodexBAvocetasNingunaSemillaSobra (Clave salida imagen)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def i : ℕ := 11767897353
def X : ℕ := 158866614272

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem relojes : iterar 2 (N 70 i 0)=X ∧ iterar 75 (N 70 i 3)=X ∧
    iterar 74 (N 70 i 1)=35303692061 ∧ iterar 75 (N 70 i 2)=35303692061 := by
  decide +kernel

theorem otros : iterar 2 (N 73 i 0)=X ∧ iterar 78 (N 73 i 1)=X ∧
    iterar 78 (N 73 i 2)=317733228542 ∧ iterar 77 (N 73 i 3)=317733228542 := by
  decide +kernel

theorem setenta : Cuarta 70 i := by
  refine ⟨by decide,Or.inr (Or.inr ⟨?_,?_⟩),?_⟩
  · exact ⟨2,by decide,75,le_rfl,relojes.1.trans relojes.2.1.symm⟩
  · exact ⟨74,by decide,75,le_rfl,relojes.2.2.1.trans relojes.2.2.2.symm⟩
  unfold Formas CodexBTrazo.Trazo
  decide +kernel

theorem setenta_y_tres : Cuarta 73 i := by
  refine ⟨by decide,Or.inl ⟨?_,?_⟩,?_⟩
  · exact ⟨2,by decide,78,le_rfl,otros.1.trans otros.2.1.symm⟩
  · exact ⟨78,le_rfl,77,by decide,otros.2.2.1.trans otros.2.2.2.symm⟩
  unfold Formas CodexBTrazo.Trazo
  decide +kernel

theorem fuera : ¬∃ k : Clave, salida k=(70,i) := by
  rw [←imagen,←exacta]
  exact setenta.2.2

theorem todas (t : ℕ) : (∃ b, Cuarta (70+6*t) b) ∧ (∃ b, Cuarta (73+6*t) b) := by
  rw [show 70+6*t=68+6*t+2 by omega,show 73+6*t=71+6*t+2 by omega]
  exact ⟨repite (j:=68) setenta t,repite (j:=71) setenta_y_tres t⟩

end CodexBAvocetasLaCuartaEnSetenta
#print axioms CodexBAvocetasLaCuartaEnSetenta.relojes
#print axioms CodexBAvocetasLaCuartaEnSetenta.otros
#print axioms CodexBAvocetasLaCuartaEnSetenta.setenta
#print axioms CodexBAvocetasLaCuartaEnSetenta.setenta_y_tres
#print axioms CodexBAvocetasLaCuartaEnSetenta.fuera
#print axioms CodexBAvocetasLaCuartaEnSetenta.todas
