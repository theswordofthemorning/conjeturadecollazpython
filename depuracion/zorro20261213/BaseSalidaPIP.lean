/- Verificación finita de la rama con lado izquierdo solamente.
   Se puede comprobar una fila sin recorrer más parámetros que el indicado. -/
import RamaFamilias
namespace RamaImpar.PIP
open Salidas Reinicios

def ladoSolo (f : Nat × Nat) : Bool :=
  let n := f.1
  let k := f.2
  let N := n+9*2^20*k
  let y := iterar 38 N
  decide (0<n ∧ n<9437184 ∧ peso 16 n=11 ∧ iterar 16 n%8=2 ∧
    peso 20 n=13 ∧ 2^18∣iterar 20 N+1 ∧ iterar 20 n%3=2 ∧
    3≤iterar 20 n ∧ 9*(iterar 20 n+1)≤16*n) &&
  limpia 38 N 43 0 (peso 38 N+2) y &&
  limpia 38 0 43 0 (peso 38 N+3) (3*y+2)

end RamaImpar.PIP
