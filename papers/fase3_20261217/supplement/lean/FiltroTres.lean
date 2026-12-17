/- Decisión por resto binario de x, condicionada por las fechas 0 y 4.
   Un resultado none significa que el filtro aritmético no decide. -/
import SelectorTres
namespace FiltroTres
open Salidas ProgresionesVisitante CribaIzquierda SelectorTres

def admite (m r a b : Nat) (p : Fila) : Bool :=
  let u := a/p.a
  let v := b/p.a
  let s := p.q*v+p.s
  a%p.a==0 && b%p.a==p.b && p.q*u≤m &&
    (s<r || (s==0 && r==0 && p.q*u<m))

def imposible (m r a b : Nat) (p : Fila) : Bool :=
  (a%p.a==0 && b%p.a != p.b%p.a) ||
    (p.a*m≤p.q*a && p.a*r+p.q*p.b≤p.q*b+p.a*p.s) ||
    (let g := Nat.gcd (27*a) p.a
     (List.range 27).all (fun i =>
       let k := m*i+r
       !normal k || (m%16==0 && r%16==14 && !especial k) ||
       (a*i+b)%g != p.b%g))

def siempre (n r : Nat) :=
  let b := termino n r
  (grupo (b%9)).any (admite (2^n) r (pendiente n r) b)

def nunca (n r : Nat) :=
  let b := termino n r
  (grupo (b%9)).all (imposible (2^n) r (pendiente n r) b)

def sumarPares : Option (Nat × Nat) → Option (Nat × Nat) → Option (Nat × Nat)
  | some (a,b), some (c,d) => some (a+c,b+d)
  | _, _ => none

def verificar : Nat → Nat → Nat → Option (Nat × Nat)
  | 0,n,r =>
    if siempre n r then some (0,0)
    else if nunca n r then some (if r%16==14 then (0,1) else (1,0)) else none
  | d+1,n,r =>
    if siempre n r then some (0,0)
    else if nunca n r then sumarPares (verificar d (n+1) r) (verificar d (n+1) (r+2^n))
    else none

end FiltroTres
