import CodexBRelojesFinitos
import CodexBRelojDelUno

/- Codex B · Dos consecutivos que coinciden en T y en C y nunca
   con los mismos pesos. Los segundos relojes se clasifican todos. -/
namespace CodexBNoventa
open Salidas Reinicios CodexBRelojesFinitos CodexBEncuentroReloj
open CodexBDesfasesAcotados CodexBSegundoReloj Hienas

set_option maxRecDepth 4096 in
theorem rutas :
    iterar 13 90=1 ∧ peso 13 90=4 ∧ iterar 59 91=1 ∧ peso 59 91=33 ∧
    iterar 59 90=1 ∧ peso 59 90=27 := by decide +kernel

theorem relojes (c : ℕ) : Empata 91 c 90 ↔ c+2∣12 := by
  obtain ⟨a,b,e,f,_⟩ := rutas
  rw [cuenta a e,diferencia,b,f]
  rfl

theorem lista (c : ℕ) :
    Empata 91 c 90 ↔ c=0 ∨ c=1 ∨ c=2 ∨ c=4 ∨ c=10 := by
  rw [relojes]
  by_cases p : c≤10
  · interval_cases c <;> decide
  have t : ¬c+2∣12 := fun h=>by have := Nat.le_of_dvd (by decide) h;omega
  omega

theorem ambas : CodexBSincronia.Coinciden 90 91 ∧
    (∃ k, C^[k] 90=C^[k] 91) ∧ ¬Pareja 91 90 := by
  refine ⟨(solo_divisiones _ _).mp ((relojes 0).mpr (by decide)),
    (solo_fecha _ _).mp ((relojes 1).mpr (by decide)),?_⟩
  intro h
  have t := (CodexBExtremoReloj.todos (by decide : 0<91)).mp h 3
  exact absurd ((relojes _).mp t) (by decide)

end CodexBNoventa
#print axioms CodexBNoventa.rutas
#print axioms CodexBNoventa.lista
#print axioms CodexBNoventa.ambas
