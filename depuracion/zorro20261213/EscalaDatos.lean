/- Gatas y Ratón. Si aún falta la visita de un paso, el prefijo
   de 72 cifras ya tiene un representante mínimo grande. -/
import PrimerasVisitas
namespace Franjas.Escala
open Salidas Reinicios AlturaVecinas Capas
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def banda (z r X A B : Nat) : Banda :=
  (max 500 (500*A/B),min (if z=0 then 1417 else 4250) (500*X/r+1))

def termina (z c r X A B : Nat) : Bool :=
  6000000000000000000≤r || X<r || (X%3==2 && 2*X≤3*r) || tapa z c (banda z r X A B)

def arbol : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,z,c,r,X,A,B => termina z c r X A B
  | k+1,z,c,r,X,A,B =>
    termina z c r X A B || (z≤4 && 0<c && [0,1].all fun bit =>
      let u := X+A*bit
      let a := u%2
      arbol k (indice z c a) (distancia z c a) (r+B*bit) (T u) (A*3^a) (2*B))

set_option maxHeartbeats 350000000 in
theorem ramas : arbol 51 2 4 1989627 4537745 (3^14) (2^21) := by decide +kernel
#print axioms ramas
