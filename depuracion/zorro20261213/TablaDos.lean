/- La tabla representa estados permitidos. Se comprueban todas las
   entradas y todas las transiciones que puedan terminar en k<9. -/
import MascarasDos
import AnclasVariables
namespace RamaImpar
set_option maxHeartbeats 3000000

def bitDos (r k D : Nat) := (mascaraDos k (min r 1)).testBit D

def admiteDos (r k D : Nat) := decide (9≤k) || bitDos r k D

def origenDos (b d : Nat) :=
  let x := 9*2^(b+1)+2^b*d-1
  x%3 != 0 || admiteDos 1 (b+1) (x/3)

def mueveDos (k D t b : Nat) :=
  let i := k+b-t
  let U := 2^b*(2*D+1)+3*(1-t)*2^i
  let V := 1+4*t*2^i
  (U-V)%3 != 0 || admiteDos (1-t) i ((U-V)/3)

def filaDos (k t : Nat) :=
  (List.range (4*2^k)).all fun D =>
    if 1≤D ∧ 3*D<10*2^k ∧ (t=1 → 2^k<D) ∧
        (admiteDos 1 k D=true ∨ (t=0 ∧ admiteDos 0 k D=true)) then
      (List.range (9+t-k)).all fun b => mueveDos k D t b
    else true

def baseDos (k : Nat) :=
  (List.range (4*2^k)).all fun D =>
    if 4*D<13*2^k ∧ (bitDos 0 k D=true ∨ bitDos 1 k D=true) then
      (k==1 && D==6) || ramasAncla 7 k D 12 0 0
    else true

end RamaImpar
