/- Valores exactos de los cuatro bordes tras entrar en el ciclo. -/
import MargenOptimo
namespace SeparacionP
open PruebaM PositivasP SieteRelojes

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

theorem par2828 : Borde 2828 148 9 := by decide +kernel
theorem impar2828 : Borde 2828 149 9 := by decide +kernel
#print axioms par2828
#print axioms impar2828

theorem parY : Borde (Y 12) 872 20 := by decide +kernel
theorem imparY : Borde (Y 12) 873 21 := by decide +kernel
#print axioms parY
#print axioms imparY

end SeparacionP
