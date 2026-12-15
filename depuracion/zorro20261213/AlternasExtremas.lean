/- Segunda salida de cada prefijo que contiene una clase de mínimos.
   En las filas completas hay una visita a cada vecino de la terna. -/
import FamiliasExtremas
import SalidaSinDerecha
import TodosLosIndices
namespace RamaImpar.Extremos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 6000000
attribute [local irreducible] iterar peso T

def plena (f : Fila) : Bool := decide (X f<Y f ∨ f.n=23766463)

def admite (n h p x m j : Nat) : Bool :=
  decide (0<m ∧ m<n ∧ iterar j m=x ∧ peso j m≤p ∧ 2^j*3^(p-peso j m)≤9*2^h)

def otra (f : Fila) : Bool :=
  let h := f.h
  let H := h+f.K
  let n := N f f.k
  let z := (X f+1)/3
  let l := if X f<Y f then (z-1,0) else (f.m,h+3)
  let r := if X f<Y f then (f.m,h+3) else (16919679,14)
  if plena f then
    decide (X f+1=3*z) &&
    admite f.n h (peso h f.n+1) (z-1) l.1 l.2 &&
    admite f.n h (peso h f.n+3) (9*z-1) r.1 r.2
  else
    limpia H 0 (H+5) 0 (peso H n+2+1) (3*iterar H n+2)

theorem daListo {n h p x m j : Nat} (v : admite n h p x m j=true) : Listo n h p x := by
  simp only [admite,decide_eq_true_eq] at v
  exact ⟨m,j,v⟩

theorem completa {f : Fila} (v : otra f=true) (c : plena f=true) : HayDos f.n f.h := by
  simp only [otra,c,if_true,Bool.and_eq_true,decide_eq_true_eq] at v
  exact ⟨_,v.1.1,daListo v.1.2,daListo v.2⟩

theorem parcial {f : Fila} (v : otra f=true) (c : plena f=false)
    (b : 2^(f.K+1)*3^(f.h-peso f.h f.n)<3^(f.K+1))
    (r : 2^f.K∣iterar f.h (N f f.k)+1)
    (e : limpia (f.h+f.K) (N f f.k) (f.h+f.K+5) 0 (peso (f.h+f.K) (N f f.k)+2)
      (iterar (f.h+f.K) (N f f.k))=true) {t a : Nat}
    (d : 2^a∣iterar f.h (N f t)+1) : SinDos (N f t) (f.h+a) := by
  simp only [otra,c,Bool.false_eq_true,if_false] at v
  apply todaProgresion b r _ d
  intro i
  apply sinPorCierre
  rw [(alzarNueve _ _ _).1,(alzarNueve _ _ _).2]
  constructor
  · intro m j g
    exact (leer e g).2
  · intro m j g
    have eq (x p : Nat) : 3*(x+3^p*i)+2=3*x+2+3^(p+1)*i := by
      rw [Nat.pow_succ',Nat.mul_assoc 3,Nat.mul_add]
      omega
    rw [eq] at g
    exact (leer v g).1 rfl

#print axioms completa
#print axioms parcial
end RamaImpar.Extremos
