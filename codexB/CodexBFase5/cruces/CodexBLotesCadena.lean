import CodexBCotasCadena

/- Codex B · La lista certificada de los padres se recorre en bloques
   para limitar el coste de reducción del núcleo. -/
namespace CodexBLotesCadena
open CodexBCotasCadena QuinceMenos
set_option maxRecDepth 30000
set_option maxHeartbeats 250000000

def tramo (i : ℕ) : Bool := ((pendientes.drop i).take 170).all fila

theorem unir {i : ℕ} (x : tramo i=true)
    (y : (pendientes.drop (i+170)).all fila=true) :
    (pendientes.drop i).all fila=true := by
  have t := congrArg (fun l=>List.all l fila) (List.take_append_drop 170 (pendientes.drop i))
  unfold tramo at x
  rw [List.all_append,List.drop_drop,x,y] at t
  exact t.symm

private theorem lote0 : tramo 0=true := by decide +kernel
private theorem lote170 : tramo 170=true := by decide +kernel
private theorem lote340 : tramo 340=true := by decide +kernel
private theorem lote510 : tramo 510=true := by decide +kernel
private theorem lote680 : tramo 680=true := by decide +kernel
private theorem lote850 : tramo 850=true := by decide +kernel
private theorem lote1020 : tramo 1020=true := by decide +kernel
private theorem lote1190 : tramo 1190=true := by decide +kernel
private theorem lote1360 : tramo 1360=true := by decide +kernel
private theorem lote1530 : tramo 1530=true := by decide +kernel
private theorem lote1700 : tramo 1700=true := by decide +kernel
private theorem lote1870 : tramo 1870=true := by decide +kernel
private theorem lote2040 : tramo 2040=true := by decide +kernel
private theorem lote2210 : tramo 2210=true := by decide +kernel
private theorem lote2380 : tramo 2380=true := by decide +kernel
private theorem lote2550 : tramo 2550=true := by decide +kernel
private theorem lote2720 : tramo 2720=true := by decide +kernel
private theorem lote2890 : tramo 2890=true := by decide +kernel
private theorem lote3060 : tramo 3060=true := by decide +kernel
private theorem lote3230 : tramo 3230=true := by decide +kernel
private theorem lote3400 : tramo 3400=true := by decide +kernel
private theorem lote3570 : tramo 3570=true := by decide +kernel
private theorem lote3740 : tramo 3740=true := by decide +kernel
private theorem lote3910 : tramo 3910=true := by decide +kernel
private theorem lote4080 : tramo 4080=true := by decide +kernel
private theorem lote4250 : tramo 4250=true := by decide +kernel
private theorem lote4420 : tramo 4420=true := by decide +kernel
private theorem lote4590 : tramo 4590=true := by decide +kernel
private theorem lote4760 : tramo 4760=true := by decide +kernel
private theorem lote4930 : tramo 4930=true := by decide +kernel
private theorem lote5100 : tramo 5100=true := by decide +kernel
private theorem lote5270 : tramo 5270=true := by decide +kernel
private theorem lote5440 : tramo 5440=true := by decide +kernel
private theorem lote5610 : tramo 5610=true := by decide +kernel
private theorem lote5780 : tramo 5780=true := by decide +kernel
private theorem lote5950 : tramo 5950=true := by decide +kernel
private theorem lote6120 : tramo 6120=true := by decide +kernel
private theorem lote6290 : tramo 6290=true := by decide +kernel
private theorem lote6460 : tramo 6460=true := by decide +kernel
private theorem lote6630 : tramo 6630=true := by decide +kernel

theorem todos : pendientes.all fila=true := by
  change (pendientes.drop 0).all fila=true
  apply unir lote0
  apply unir lote170
  apply unir lote340
  apply unir lote510
  apply unir lote680
  apply unir lote850
  apply unir lote1020
  apply unir lote1190
  apply unir lote1360
  apply unir lote1530
  apply unir lote1700
  apply unir lote1870
  apply unir lote2040
  apply unir lote2210
  apply unir lote2380
  apply unir lote2550
  apply unir lote2720
  apply unir lote2890
  apply unir lote3060
  apply unir lote3230
  apply unir lote3400
  apply unir lote3570
  apply unir lote3740
  apply unir lote3910
  apply unir lote4080
  apply unir lote4250
  apply unir lote4420
  apply unir lote4590
  apply unir lote4760
  apply unir lote4930
  apply unir lote5100
  apply unir lote5270
  apply unir lote5440
  apply unir lote5610
  apply unir lote5780
  apply unir lote5950
  apply unir lote6120
  apply unir lote6290
  apply unir lote6460
  apply unir lote6630
  rw [List.drop_eq_nil_of_le (by rw [QuinceMenos.cuenta])]
  rfl

end CodexBLotesCadena
#print axioms CodexBLotesCadena.todos
