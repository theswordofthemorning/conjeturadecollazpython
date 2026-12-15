/- Cuatro progresiones cuyas primeras salidas PI fuerzan la misma
   relación 9m=8n+7 con el visitante del reloj extremo. -/
import UnicoDerecho
import TresPasosMas
import EjemplosArbol
namespace RamaImpar.Tardia
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 195000000
set_option maxRecDepth 55000

structure Inicio where
  n : Nat
  h : Nat
  K : Nat
  k : Nat

def inicios : List Inicio := [⟨9426031,21,18,186229⟩, ⟨40235119,23,21,897814⟩,
  ⟨18218095,23,21,754908⟩, ⟨134606959,27,24,1659632⟩]

def revisa (f : Inicio) : Bool :=
  let b := f.n
  let h := f.h
  let H := h+f.K
  let n := b+9*2^h*f.k
  let x := iterar h b
  let y := iterar H n
  let w := peso h b
  let m := (8*b+7)/9
  let M := (8*n+7)/9
  decide (0<b ∧ 0<m ∧ m<b ∧ 9*m=8*b+7 ∧ 9*M=8*n+7 ∧ x+1=3*(x/3+1) ∧
    0<x/3 ∧ x/3<b ∧ 3^(w+1)≤9*2^h ∧ iterar (h+3) m=3*x+2 ∧ peso (h+3) m=w+3 ∧
    2^(f.K+1)*3^(h-w)<3^(f.K+1) ∧ 2^f.K∣iterar h n+1 ∧
    9*2^(h+2)<3^(w+3) ∧
    ((h=23 ∧ x<2*b ∧ 3^(w+2)≤9*2^(h+1)) ∨ (h≠23 ∧ 9*2^(h+1)<3^(w+2)))) &&
  limpia H n (H+5) 0 (peso H n+2) y &&
  unica H M (H+5) 0 (peso H n+3) (3*y+2)

theorem cuatro : inicios.all revisa=true := by decide +kernel

#print axioms cuatro
end RamaImpar.Tardia
