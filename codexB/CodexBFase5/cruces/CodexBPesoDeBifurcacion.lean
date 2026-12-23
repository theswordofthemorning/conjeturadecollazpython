import CodexBPrecioDeLectura

/- Codex B · El único coeficiente que podría costar dos factores
   de tres fuerza un impar más en la rama opuesta. -/
namespace CodexBPesoDeBifurcacion
open Salidas Reinicios QuinceMenos CodexBArranque CodexBUltimoBrazo CodexBRestosDeEntrada
open CodexBNudoDeV (En origen)
variable {r s w a : ℕ}

set_option maxHeartbeats 260000000 in
set_option maxRecDepth 58000 in
theorem comprueba : pendientes.all
    (fun r=>decide (4*iterar 16 r%81=77 → 12≤peso 16 r))=true := by decide +kernel

attribute [local irreducible] T iterar peso pendientes
theorem doce (p : En r w) (f : 4*iterar 16 w=27*V a+50) : 12≤peso 16 w := by
  have h := of_decide_eq_true (List.all_eq_true.mp comprueba _ p.1)
  have e := prefijo p
  rw [V] at f
  rw [origen p,CodexBArranque.traslada _ le_rfl]
  exact h (by omega)

end CodexBPesoDeBifurcacion
#print axioms CodexBPesoDeBifurcacion.comprueba
#print axioms CodexBPesoDeBifurcacion.doce
