import CodexBSeparacionCorta

/- Codex B · Verificación de las dos separaciones sobre la lista original
   de QuinceMenos. Cada bloque se decide en el núcleo. -/
namespace CodexBSeparacionVerificada
open CodexBSeparacionCorta QuinceMenos
set_option maxRecDepth 48000
set_option maxHeartbeats 150000000
set_option Elab.async false

def tramo (i : ℕ) := ((pendientes.drop i).take 400).all bien

theorem une {i : ℕ} (h : tramo i=true) (p : (pendientes.drop (i+400)).all bien=true) :
    (pendientes.drop i).all bien=true := by
  rw [←List.take_append_drop 400 (pendientes.drop i),List.all_append,List.drop_drop,
    p,Bool.and_true]
  exact h

private theorem c0 : tramo 0=true := by decide +kernel
private theorem c1 : tramo 400=true := by decide +kernel
private theorem c2 : tramo 800=true := by decide +kernel
private theorem c3 : tramo 1200=true := by decide +kernel
private theorem c4 : tramo 1600=true := by decide +kernel
private theorem c5 : tramo 2000=true := by decide +kernel
private theorem c6 : tramo 2400=true := by decide +kernel
private theorem c7 : tramo 2800=true := by decide +kernel
private theorem c8 : tramo 3200=true := by decide +kernel
private theorem c9 : tramo 3600=true := by decide +kernel
private theorem c10 : tramo 4000=true := by decide +kernel
private theorem c11 : tramo 4400=true := by decide +kernel
private theorem c12 : tramo 4800=true := by decide +kernel
private theorem c13 : tramo 5200=true := by decide +kernel
private theorem c14 : tramo 5600=true := by decide +kernel
private theorem c15 : tramo 6000=true := by decide +kernel
private theorem c16 : tramo 6400=true := by decide +kernel

theorem todos : pendientes.all bien=true := by
  change (pendientes.drop 0).all bien=true
  apply une c0
  apply une c1
  apply une c2
  apply une c3
  apply une c4
  apply une c5
  apply une c6
  apply une c7
  apply une c8
  apply une c9
  apply une c10
  apply une c11
  apply une c12
  apply une c13
  apply une c14
  apply une c15
  apply une c16
  rw [List.drop_eq_nil_of_le (by rw [QuinceMenos.cuenta])]
  rfl

attribute [local irreducible] pendientes
theorem todas {r : ℕ} (p : CodexBArranque.Padre r) : bien r=true :=
  List.all_eq_true.mp todos _ p

end CodexBSeparacionVerificada
#print axioms CodexBSeparacionVerificada.todos
#print axioms CodexBSeparacionVerificada.todas

