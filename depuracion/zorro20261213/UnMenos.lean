/- Para deshacer la última entrada impar del izquierdo de una racha,
   el predecesor alternativo es el centro anterior menos uno. -/
import PrimeraRuptura
namespace RamaImpar.Dos
open Salidas Reinicios

def vecinoCorto (x w g : Nat) : Bool :=
  let M := 3^(w+g)
  let A := 2^g
  let X := 3^g*(x+1)
  let y := (X*((M+1)/2)^g+M-2)%M
  (A*y+2*A)%M == X%M && seco 25 y (w+g) (17-w) (3^(w+g)) (2^(16+g))

def tresVecinos (r : Nat) : Bool :=
  let x := iterar 16 r
  let w := peso 16 r
  vecinoCorto x w 1 && vecinoCorto x w 2 && vecinoCorto x w 3

theorem vecinoLargo : seco 11 79 4 6 (3^15) (2^20)=true := by decide +kernel

#print axioms vecinoLargo
end RamaImpar.Dos
