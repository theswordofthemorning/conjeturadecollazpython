/- Inversión de los siete niveles derechos aún sin comprobar.
   Cada terna indica distancia, menor y reloj en el corte 20. -/
import BaseSalidaPIP
namespace RamaImpar.PIP
open Salidas Reinicios

def invitado (b : Nat) : Nat × Nat × Nat :=
  match b%589824 with
  | 56431 => (4,695295,16)
  | 62575 => (2,1104199,23)
  | 187503 => (4,105471,16)
  | 274075 => (4,7059367,23)
  | 334447 => (4,821575,23)
  | 384111 => (4,1874943,16)
  | 449647 => (4,4234239,16)
  | 580719 => (4,3644415,16)
  | _ => (0,0,0)

def derecho (x d : Nat) := 3^d*(x+1)-1

def compruebaNivel (f : Nat × Nat) (i : Nat) : Bool :=
  let b := f.1
  let d := i+2
  let p := invitado b
  if p.1=d then
    let m := p.2.1
    let j := p.2.2
    decide (0<m ∧ m<b ∧ iterar j m=derecho (iterar 20 b) d ∧
      peso j m≤15+d ∧ 2^j*3^(15+d-peso j m)≤9*2^20)
  else
    let N := b+9*2^20*f.2
    limpia 38 0 43 0 (33+d) (derecho (iterar 38 N) d)

def niveles (f : Nat × Nat) : Bool :=
  decide ((invitado f.1).1=0 ∨ (invitado f.1).1=2 ∨ (invitado f.1).1=4) &&
  (List.range 7).all (compruebaNivel f)

end RamaImpar.PIP
