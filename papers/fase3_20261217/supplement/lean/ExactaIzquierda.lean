/- Test uniforme de visitas a un extremo anterior, sin pasos del visitante. -/
import CribaIzquierda
namespace ExactaIzquierda
open Salidas TresUnos RaicesGrafo CribaIzquierda

def buena (n r : Nat) := sirve 9 2 n r || sirve 81 20 n r

def vacia (n r : Nat) :=
  let a := pendiente n r
  let b := termino n r
  (a%9==0 && b%9!=2) || ((a≥9*2^n && b≥9*r+2) &&
      ((a%81==0 && b%81!=20) || (a≥81*2^n && b≥81*r+20)))

def uniforme : Nat → Nat → Nat → Bool
  | 0,n,r => buena n r || vacia n r
  | d+1,n,r => buena n r || (vacia n r && uniforme d (n+1) r && uniforme d (n+1) (r+2^n))

set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
set_option Elab.async false

theorem par : uniforme 19 1 0=true := by decide +kernel
#print axioms par
theorem impar : uniforme 19 1 1=true := by decide +kernel
#print axioms impar
end ExactaIzquierda
