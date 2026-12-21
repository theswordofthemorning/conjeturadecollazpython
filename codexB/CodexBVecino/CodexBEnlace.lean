import VueltaVecina
import Mathlib.Tactic.LinearCombination

/- Codex B · Verificación de tablas de cualquier tamaño. La relación es
   la de EnlacePar, fase 4. Se usa directamente Salidas.T y su bit Nat. -/
namespace CodexBEnlace
open Salidas Reinicios

structure Dato where
  p : Int
  q : Int
  d : Int
  par : Nat
  impar : Nat
  deriving DecidableEq

abbrev Tabla := Array Dato

def fila (A : Tabla) (i : Nat) : Dato := A.getD i ⟨1,1,0,0,0⟩

def paso (f : Dato) (i : Nat) : Nat := if i=0 then f.par else f.impar

def cumple (f : Dato) (x y : Nat) := f.q*(y:Int)=f.p*x+f.d

def factor (i : Int) := 1+2*i

def verifica (f g : Dato) (i : Int) : Bool :=
  let b := (i+f.d)%2
  decide (f.p%2=1 ∧ f.q%2=1 ∧
    g.q*factor b*f.p=f.q*g.p*factor i ∧
    g.q*(factor b*f.d+f.q*b)=f.q*(g.p*i+2*g.d))

theorem formula (x : Nat) :
    2*(T x:Int)=factor ((x:Int)%2)*x+(x:Int)%2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · rw [show (x:Int)%2=0 by omega]
    simp [T,h,factor]
    omega
  rw [show (x:Int)%2=1 by omega]
  simp [T,h,factor]
  omega

theorem arista {f g : Dato} {x y : Nat} (e : cumple f x y)
    (h : verifica f g ↑(x%2)=true) : cumple g (T x) (T y) := by
  rw [show ((x%2:Nat):Int)=(x:Int)%2 by omega] at h
  simp only [verifica,decide_eq_true_eq] at h
  obtain ⟨p,q,z,k⟩:=h
  have b : (y:Int)%2=((x:Int)%2+f.d)%2 := by
    have t:=congrArg (fun v : Int => v%2) e
    change f.q*(y:Int)%2=(f.p*x+f.d)%2 at t
    rw [Int.mul_emod,Int.add_emod,Int.mul_emod f.p,p,q] at t
    omega
  rw [←b] at z k
  unfold cumple at e ⊢
  apply mul_left_cancel₀ (by omega : 2*f.q≠0)
  linear_combination f.q*g.q*(formula y) - f.q*g.p*(formula x)
    + g.q*factor ((y:Int)%2)*e + (x:Int)*z + k

def revisa (A : Tabla) (s i : Nat) : Bool :=
  let f:=fila A s
  let t:=paso f i
  decide (t=0) || (decide (t<A.size) && verifica f (fila A t) i)

def buena (A : Tabla) : Prop :=
  2<A.size ∧ fila A 0=⟨1,1,0,0,0⟩ ∧ fila A 1=⟨1,1,0,1,1⟩ ∧
  (fila A 2).q=3 ∧ (fila A 2).p=1 ∧ (fila A 2).d=(-2) ∧
  (List.range A.size).all (fun s => revisa A s 0 && revisa A s 1)=true

def relacion (A : Tabla) (s x y : Nat) := s<A.size ∧ (s=0 ∨ cumple (fila A s) x y)

theorem avanza {A : Tabla} {s x y : Nat} (a : buena A) (e : relacion A s x y) :
    relacion A (paso (fila A s) (x%2)) (T x) (T y) := by
  obtain ⟨hs,rfl|e⟩:=e
  · rw [a.2.1]
    simp only [paso,ite_self]
    exact ⟨hs,Or.inl rfl⟩
  have v:=List.all_eq_true.mp a.2.2.2.2.2.2 s (List.mem_range.mpr hs)
  have b : revisa A s (x%2)=true := by
    rcases Nat.mod_two_eq_zero_or_one x with h|h
    · rw [h]; exact (Bool.and_eq_true _ _).mp v |>.1
    rw [h]; exact (Bool.and_eq_true _ _).mp v |>.2
  simp only [revisa,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at b
  rcases b with g|⟨g,h⟩
  · rw [g]
    exact ⟨by have :=a.1; omega,Or.inl rfl⟩
  exact ⟨g,Or.inr (arista e h)⟩

def estado (A : Tabla) : Nat → Nat → Nat → Nat
  | 0,s,_ => s
  | n+1,s,x => estado A n (paso (fila A s) (x%2)) (T x)

theorem mantiene {A : Tabla} {s x y : Nat} (a : buena A) (e : relacion A s x y) (n : Nat) :
    relacion A (estado A n s x) (iterar n x) (iterar n y) := by
  induction n generalizing s x y with
  | zero => exact e
  | succ n ih => exact ih (avanza a e)

theorem socio {A : Tabla} {x t n : Nat} (a : buena A) (d : x+1=2^16*t)
    (e : estado A n 2 (iterar 16 x)=1) :
    0<x-1 ∧ x-1<x ∧ iterar (16+n) (x-1)=iterar (16+n) x := by
  have ⟨h,_,uno,q,p,b,_⟩:=a
  have x0:=VueltaVecina.escalon d (show 0≤16 by decide)
  have x1:=VueltaVecina.escalon d (show 1≤16 by decide)
  rw [show x+1-2^0=x by omega] at x0
  rw [show x+1-2^1=x-1 by omega] at x1
  have r : relacion A 2 (iterar 16 x) (iterar 16 (x-1)) := by
    refine ⟨h,Or.inr ?_⟩
    unfold cumple
    rw [p,q,b]
    omega
  obtain ⟨_,k⟩:=mantiene a r n
  rw [e] at k
  have g:=k.resolve_left (by decide)
  rw [uno] at g
  change 1*(iterar n (iterar 16 (x-1)):Int)=1*(iterar n (iterar 16 x):Int)+0 at g
  rw [sumar,sumar 16 n x]
  omega

#print axioms avanza
#print axioms socio
end CodexBEnlace
