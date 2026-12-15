/- El derecho 2 al leer dos pares tiene ecuación 4Y=3^(s+1) q+5.
   Se cruza cada cifra de q con la misma cifra usada por el origen. -/
import PrimeraRuptura
namespace RamaImpar.Dos
open Salidas Reinicios
set_option maxRecDepth 30000
set_option maxHeartbeats 420000000

def derechaPP (s g r : Nat) : Bool :=
  let k := s+1+g
  let M := 3^k
  let R := 3^(s+1)*r+5
  let y := (R*((M+1)/2)^2)%M
  (4*y)%M == R%M && seco (k+8) y k 7 (3^(12+s)) (2^(18+s))

def ramasPP (s : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | b+1,g,r =>
    derechaPP s g r || origenCorto s g r ||
      (ramasPP s b (g+1) r &&
       ramasPP s b (g+1) (r+3^g) &&
       ramasPP s b (g+1) (r+2*3^g))

theorem cortaPP : (List.range 5).all (fun i => ramasPP (i+2) 12 0 0)=true := by
  decide +kernel

theorem largaPP : derechaPP 7 0 0=true := by decide +kernel

#print axioms cortaPP
#print axioms largaPP
end RamaImpar.Dos
