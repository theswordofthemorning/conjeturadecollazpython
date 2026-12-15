/- Una fila por cada resto módulo nueve de la lista pendiente.
   El visitante puede llegar por la entrada par o por la impar. -/
import InversaExtrema
import TresPasosMas
namespace RamaImpar.Extremos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 290000000
set_option maxRecDepth 60000

structure Fila where
  n : Nat
  m : Nat
  h : Nat
  K : Nat
  k : Nat

def filas : List Fila := [
  ⟨9426031,8378695,21,18,186229⟩,
  ⟨39775231,35355759,24,21,1309317⟩,
  ⟨29553268731,26269572207,32,29,494919530⟩,
  ⟨24614951931,21879957275,32,29,310662211⟩,
  ⟨4157856613659,3695872545471,40,37,15603602337⟩]

def N (f : Fila) (t : Nat) := f.n+9*2^f.h*t
def M (f : Fila) (t : Nat) := f.m+2^(f.h+3)*t
def X (f : Fila) := iterar f.h f.n
def Y (f : Fila) := iterar (f.h+3) f.m
def W (f : Fila) := peso f.h f.n+2
def P (f : Fila) := peso (f.h+3) f.m

def empareja (x y w p : Nat) : Prop :=
  x%3=2 ∧ y%3=2 ∧ ((y=3*x+2 ∧ p=w+1) ∨ (x=3*y+2 ∧ w=p+1))

instance (x y w p : Nat) : Decidable (empareja x y w p) := by
  unfold empareja; infer_instance

def revisa (f : Fila) : Bool :=
  let n := N f f.k
  let m := M f f.k
  let h := f.h
  let H := h+f.K
  let B := h+2-min (W f) (P f)
  decide (0<f.m ∧ f.m<f.n ∧ 2≤P f ∧ empareja (X f) (Y f) (W f) (P f) ∧
      9*2^(h+1)<3^min (W f) (P f) ∧ 2^(f.K+1)*3^B<3^(f.K+1) ∧
      2^f.K∣iterar h n+1 ∧ 2^f.K∣iterar (h+3) m+1) &&
  limpia H n (H+5) 0 (peso H n+2) (iterar H n) &&
  extrema n H m (H+5) 0 (peso (H+3) m) (iterar (H+3) m)

theorem cinco : filas.all revisa=true := by decide +kernel

#print axioms cinco
end RamaImpar.Extremos
