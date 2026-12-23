import CodexBComprobacionDeCita

/- Codex B · Se comprueban los 6800 padres originales y la lectura
   de cada prefijo. La división en bloques acota la memoria. -/
namespace CodexBLotesDeCita
open CodexBComprobacionDeCita QuinceMenos
set_option maxRecDepth 40000
set_option maxHeartbeats 200000000
set_option Elab.async false

theorem lecturas : (List.range 9216).all leeBien=true := by decide +kernel

def tramo (i : ℕ) := ((pendientes.drop i).take 340).all certifica

theorem unir {i : ℕ} (x : tramo i=true)
    (y : (pendientes.drop (i+340)).all certifica=true) :
    (pendientes.drop i).all certifica=true := by
  have t := congrArg (fun l=>List.all l certifica) (List.take_append_drop 340 (pendientes.drop i))
  unfold tramo at x
  rw [List.all_append,List.drop_drop,x,y] at t
  exact t.symm

private theorem lote0 : tramo 0=true := by decide +kernel
private theorem lote1 : tramo 340=true := by decide +kernel
private theorem lote2 : tramo 680=true := by decide +kernel
private theorem lote3 : tramo 1020=true := by decide +kernel
private theorem lote4 : tramo 1360=true := by decide +kernel
private theorem lote5 : tramo 1700=true := by decide +kernel
private theorem lote6 : tramo 2040=true := by decide +kernel
private theorem lote7 : tramo 2380=true := by decide +kernel
private theorem lote8 : tramo 2720=true := by decide +kernel
private theorem lote9 : tramo 3060=true := by decide +kernel
private theorem lote10 : tramo 3400=true := by decide +kernel
private theorem lote11 : tramo 3740=true := by decide +kernel
private theorem lote12 : tramo 4080=true := by decide +kernel
private theorem lote13 : tramo 4420=true := by decide +kernel
private theorem lote14 : tramo 4760=true := by decide +kernel
private theorem lote15 : tramo 5100=true := by decide +kernel
private theorem lote16 : tramo 5440=true := by decide +kernel
private theorem lote17 : tramo 5780=true := by decide +kernel
private theorem lote18 : tramo 6120=true := by decide +kernel
private theorem lote19 : tramo 6460=true := by decide +kernel
private theorem vacio : (pendientes.drop 6800).all certifica=true := by
  rw [List.drop_eq_nil_of_le (by rw [CodexBTachaPadres.padres.1])]
  rfl

theorem todos : pendientes.all certifica=true := by
  have q : (pendientes.drop 0).all certifica=true :=
    unir lote0 (unir lote1 (unir lote2 (unir lote3 (
    unir lote4 (unir lote5 (unir lote6 (unir lote7 (
    unir lote8 (unir lote9 (unir lote10 (unir lote11 (
    unir lote12 (unir lote13 (unir lote14 (unir lote15 (
    unir lote16 (unir lote17 (unir lote18 (unir lote19 (vacio))))))))))))))))))))
  simpa only [List.drop_zero] using q

end CodexBLotesDeCita
#print axioms CodexBLotesDeCita.lecturas
#print axioms CodexBLotesDeCita.todos
