/- Los primeros cuatro bloques. Cada dígito ternario de q determina
   un residuo del origen y del posible visitante derecho a la vez. -/
import ArbolResiduo
import PosicionBloque
namespace RamaImpar
open Salidas Reinicios

def invOnce (m : Nat) : Nat :=
  let b := ((List.range 11).find? fun i => (1+i*m)%11==0).getD 0
  (1+b*m)/11

def residuoY (h D r M : Nat) :=
  ((r+M*D-D)*invOnce M*((M+1)/2)^h)%M

def casoCorto (s E i a g r : Nat) : Bool :=
  let h := 4*E+i+1
  let v := 3*E+i
  let k := s+v+1+g
  let c := 3^(v+1)*(11*(3^s*r)+27)
  let D := 2^h*(3*marca i+11*(3-a))
  let y := residuoY h D c (3^k)
  (2^h*11*y+D)%(3^k)==c%(3^k) &&
    seco (k+E+7) y k (E+6) (3^(12+s+v)) (2^(16+s+h))

def origenCorto (s g r : Nat) : Bool :=
  let x := (2^s*r+3^g-1)%3^g
  (x+1)%3^g==(2^s*r)%3^g && imposible (g+6) g 5 x

def cruzaCorto (s E i a : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | b+1,g,r =>
    casoCorto s E i a g r || origenCorto s g r ||
      (cruzaCorto s E i a b (g+1) r &&
       cruzaCorto s E i a b (g+1) (r+3^g) &&
       cruzaCorto s E i a b (g+1) (r+2*3^g))

def cubreCorto (s E i a : Nat) : Bool :=
  if s=5 then casoCorto 5 E i a 0 0 else cruzaCorto s E i a 11 0 0

def loteCorto (s E : Nat) : Bool :=
  (List.range 4).all fun i =>
    (decide (E=0 ∧ i=0) || cubreCorto s E i 1) && cubreCorto s E i 2

end RamaImpar
