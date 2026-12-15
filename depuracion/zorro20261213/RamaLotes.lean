/- Certificado sobre la propia lista de Ratón y Leonas. Se divide el chequeo
   en cuarenta tramos para limitar el consumo del núcleo. -/
import RamaCortes
namespace RamaImpar
open QuinceMenos
set_option maxRecDepth 30000
set_option maxHeartbeats 250000000

def tramo (i : Nat) : Bool := ((pendientes.drop i).take 170).all hoja

theorem unir {i : Nat} (x : tramo i = true)
    (y : (pendientes.drop (i+170)).all hoja = true) :
    (pendientes.drop i).all hoja = true := by
  have t := congrArg (fun l => List.all l hoja) (List.take_append_drop 170 (pendientes.drop i))
  unfold tramo at x
  rw [List.all_append,List.drop_drop,x,y] at t
  exact t.symm

private theorem fila0 : tramo 0 = true := by decide +kernel
private theorem fila170 : tramo 170 = true := by decide +kernel
private theorem fila340 : tramo 340 = true := by decide +kernel
private theorem fila510 : tramo 510 = true := by decide +kernel
private theorem fila680 : tramo 680 = true := by decide +kernel
private theorem fila850 : tramo 850 = true := by decide +kernel
private theorem fila1020 : tramo 1020 = true := by decide +kernel
private theorem fila1190 : tramo 1190 = true := by decide +kernel
private theorem fila1360 : tramo 1360 = true := by decide +kernel
private theorem fila1530 : tramo 1530 = true := by decide +kernel
private theorem fila1700 : tramo 1700 = true := by decide +kernel
private theorem fila1870 : tramo 1870 = true := by decide +kernel
private theorem fila2040 : tramo 2040 = true := by decide +kernel
private theorem fila2210 : tramo 2210 = true := by decide +kernel
private theorem fila2380 : tramo 2380 = true := by decide +kernel
private theorem fila2550 : tramo 2550 = true := by decide +kernel
private theorem fila2720 : tramo 2720 = true := by decide +kernel
private theorem fila2890 : tramo 2890 = true := by decide +kernel
private theorem fila3060 : tramo 3060 = true := by decide +kernel
private theorem fila3230 : tramo 3230 = true := by decide +kernel
private theorem fila3400 : tramo 3400 = true := by decide +kernel
private theorem fila3570 : tramo 3570 = true := by decide +kernel
private theorem fila3740 : tramo 3740 = true := by decide +kernel
private theorem fila3910 : tramo 3910 = true := by decide +kernel
private theorem fila4080 : tramo 4080 = true := by decide +kernel
private theorem fila4250 : tramo 4250 = true := by decide +kernel
private theorem fila4420 : tramo 4420 = true := by decide +kernel
private theorem fila4590 : tramo 4590 = true := by decide +kernel
private theorem fila4760 : tramo 4760 = true := by decide +kernel
private theorem fila4930 : tramo 4930 = true := by decide +kernel
private theorem fila5100 : tramo 5100 = true := by decide +kernel
private theorem fila5270 : tramo 5270 = true := by decide +kernel
private theorem fila5440 : tramo 5440 = true := by decide +kernel
private theorem fila5610 : tramo 5610 = true := by decide +kernel
private theorem fila5780 : tramo 5780 = true := by decide +kernel
private theorem fila5950 : tramo 5950 = true := by decide +kernel
private theorem fila6120 : tramo 6120 = true := by decide +kernel
private theorem fila6290 : tramo 6290 = true := by decide +kernel
private theorem fila6460 : tramo 6460 = true := by decide +kernel
private theorem fila6630 : tramo 6630 = true := by decide +kernel

theorem completas : pendientes.all hoja = true := by
  suffices v : (pendientes.drop 0).all hoja = true by simpa using v
  apply unir fila0
  apply unir fila170
  apply unir fila340
  apply unir fila510
  apply unir fila680
  apply unir fila850
  apply unir fila1020
  apply unir fila1190
  apply unir fila1360
  apply unir fila1530
  apply unir fila1700
  apply unir fila1870
  apply unir fila2040
  apply unir fila2210
  apply unir fila2380
  apply unir fila2550
  apply unir fila2720
  apply unir fila2890
  apply unir fila3060
  apply unir fila3230
  apply unir fila3400
  apply unir fila3570
  apply unir fila3740
  apply unir fila3910
  apply unir fila4080
  apply unir fila4250
  apply unir fila4420
  apply unir fila4590
  apply unir fila4760
  apply unir fila4930
  apply unir fila5100
  apply unir fila5270
  apply unir fila5440
  apply unir fila5610
  apply unir fila5780
  apply unir fila5950
  apply unir fila6120
  apply unir fila6290
  apply unir fila6460
  apply unir fila6630
  rw [List.drop_eq_nil_of_le (by rw [QuinceMenos.cuenta]; decide)]
  rfl

#print axioms completas
end RamaImpar
