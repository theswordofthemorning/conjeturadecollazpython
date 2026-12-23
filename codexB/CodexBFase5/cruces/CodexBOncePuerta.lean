import CodexBOnceSufijo

/- Codex B · El árbol de doce niveles sólo admite dos salidas
   para las dos clases difíciles. Cada una obliga su residuo. -/
namespace CodexBOncePuerta
open Salidas CodexBOnceSufijo

set_option maxRecDepth 46000 in
set_option maxHeartbeats 160000000 in
theorem completa : recorre 12 251 1 251 1=true := by decide +kernel

theorem salida {i g : ℕ} (l : i≤12) (p : 251≤g) :
    Unica i 12 g (iterar i g) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le p
  simpa only [one_mul] using correcto completa t i l

end CodexBOncePuerta
#print axioms CodexBOncePuerta.completa
#print axioms CodexBOncePuerta.salida
