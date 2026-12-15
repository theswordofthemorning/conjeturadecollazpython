import RamaImpar
import QuinceMenos
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxRecDepth 20000
set_option maxHeartbeats 120000000
-- j inversiones, p factores de tres libres, y término constante.
-- r=0 prohíbe toda salida. Si r>0 sólo se admite la identidad inicial.
def limpia (h r : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | k+1, j, p, y =>
    if j+p>h+3 then true else
    ((9*2^h < 2^j*3^p || (j==h && y==r && p==2 && r != 0)) &&
     limpia h r k (j+1) p (2*y) &&
     (p==0 || y%3 != 2 || limpia h r k (j+1) (p-1) ((2*y-1)/3)))

-- d es el índice del levantamiento a 18 bits con dos entradas impares tras 16.
def hoja (r : Nat) : Bool :=
  let y := iterar 16 r
  let p := peso 16 r+2
  13 ≤ p && (List.range 4).all fun d =>
    let x := y+3^p*d
    if x%4 != 3 then true else
    let u := T (T x)
    u%9 == 8 && limpia 18 (r+589824*d) 23 0 (p+2) u && limpia 18 0 23 0 (p+3) (3*u+2)

end RamaImpar
