/- Tres pruebas de suficiencia separadas, una por cada parte módulo cinco. -/
import RamasTabla

namespace Ramas
open Salidas Copa Banda SieteRelojes

theorem camino {c : Nat} (hc : c≤2) : ∀ n, 1<n → Reuniones c → Cae n := by
  rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl
  · exact descenso_0
  · exact descenso_1
  · exact descenso_2

theorem criterio {c : Nat} (hc : c≤2) : (∀ n, 0<n → Llega n) ↔
    ∀ x, Saltos c x → Acierto x := by
  constructor
  · intro h x hx
    unfold Saltos at hx
    exact SieteRelojes.equivalencia.mp h x (by omega)
  intro he
  exact concluir (camino hc) (suficientes hc he)

theorem once : (∀ n, 0<n → Llega n) ↔ ∀ k : Nat, Acierto (15*k+11) := by
  rw [criterio (c:=0) (by decide)]
  constructor
  · intro h k
    exact h _ (by unfold Saltos; omega)
  intro h x hx
  unfold Saltos at hx
  have he : 15*(x/15)+11=x := by omega
  exact he ▸ h (x/15)

theorem dos_cinco : (∀ n, 0<n → Llega n) ↔
    ∀ x : Nat, x%15=2 ∨ x%15=5 → Acierto x := by
  simpa [Saltos] using criterio (c:=2) (by decide)

theorem ocho_catorce : (∀ n, 0<n → Llega n) ↔
    ∀ x : Nat, x%15=8 ∨ x%15=14 → Acierto x := by
  simpa [Saltos] using criterio (c:=1) (by decide)

theorem disjuntos {n : Nat} (hn : 0<n) (hf : ¬ Llega n) :
    (∃ x, x%15=11 ∧ ¬Acierto x) ∧
    (∃ x, (x%15=2 ∨ x%15=5) ∧ ¬Acierto x) ∧
    (∃ x, (x%15=8 ∨ x%15=14) ∧ ¬Acierto x) := by
  have ht : ∀ c, c≤2 → ∃ x, Saltos c x ∧ ¬Acierto x := by
    intro c hc
    apply Classical.byContradiction
    intro hr
    apply hf
    apply (criterio hc).mpr _ n hn
    intro x hx
    exact Classical.byContradiction (fun h => hr ⟨x,hx,h⟩)
  exact ⟨by simpa [Saltos] using ht 0 (by decide),
    by simpa [Saltos] using ht 2 (by decide),
    by simpa [Saltos] using ht 1 (by decide)⟩

#print axioms once
#print axioms dos_cinco
#print axioms ocho_catorce
#print axioms disjuntos
end Ramas
