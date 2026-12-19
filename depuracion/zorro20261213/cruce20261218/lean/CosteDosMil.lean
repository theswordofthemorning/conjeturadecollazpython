import DosMilCifras
import CriterioCamaleonas

/- Los costes usan el lector óptimo de Camaleonas. -/
namespace Baile.Larga
open Salidas Camaleonas TresUnos
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem impares : peso 8211 a=4115 ∧ peso 8211 b=4016 := by decide +kernel

theorem minimoA : tramos 8211 a = 2032 := by decide +kernel
theorem minimoB : tramos 8211 b = 2038 := by decide +kernel

theorem cotas : 2^6522≤iterar 8211 a ∧ iterar 8211 a<2^6523 ∧
    2^6365≤iterar 8211 b ∧ iterar 8211 b<2^6366 ∧
    3^98 * iterar 8211 b < iterar 8211 a := by decide +kernel

#print axioms impares
#print axioms minimoA
#print axioms minimoB
#print axioms cotas
end Baile.Larga
