/- Vecinos situados dos a seis niveles por encima del centro. El
   exponente fijo en el corte 16 es el del padre más la diferencia. -/
import RamaCortes
namespace RamaImpar.Altos
open Salidas Reinicios

def altos (r : Nat) : Bool :=
  let y := iterar 16 r+1
  let p := peso 16 r+2
  (List.range 5).all fun i =>
    limpia 16 0 21 0 (p+(2+i)) (3^(2+i)*y-1)

end RamaImpar.Altos
