import Reinicios

/- Codex B. Una rama por residuo módulo 9 y nueve visitantes
   simultáneos. El tiempo del origen es fijo en cada certificado. -/
namespace CodexBNueve
open Salidas Reinicios
set_option maxHeartbeats 1000000

structure Visitante where
  y : Nat
  d : Nat
  salto : Nat

structure Columna where
  j : Nat
  q : Nat
  r : Nat
  b : Nat
  t : Nat
  visitas : List Visitante

def inicio (c : Columna) := c.r+589824*c.t
def periodo (c : Columna) := 589824*3^c.b
def origen (c : Columna) (k : Nat) := c.r+589824*(c.t+3^c.b*k)
def dado (c : Columna) (f : Nat) := c.visitas.getD f ⟨0,0,0⟩
def base (c : Columna) := periodo c/2^c.j

def nueve (x j q : Nat) : Prop :=
  ∀ f<9, ∃ y d, 0<y ∧ y<x ∧ y%4=3 ∧ y%9=f ∧
    2≤d ∧ d≤j+q ∧ iterar d y=iterar j x

def evalua (c : Columna) (f : Nat) (a : Visitante) : Prop :=
  0<a.y ∧ a.y<inicio c ∧ a.y%4=3 ∧ a.y%9=f ∧ 2≤a.d ∧ a.d≤c.j+c.q ∧
  2^a.d*a.salto≤periodo c ∧ (2^a.d*a.salto)%4=0 ∧ (2^a.d*a.salto)%9=0 ∧
  2^c.j*base c=periodo c ∧ iterar a.d a.y=iterar c.j (inicio c) ∧
  3^peso a.d a.y*a.salto=3^peso c.j (inicio c)*base c

instance (c : Columna) (f : Nat) (a : Visitante) : Decidable (evalua c f a) := by
  unfold evalua; infer_instance

def correcta (c : Columna) : Bool :=
  (List.range 9).all (fun f => decide (evalua c f (dado c f)))

theorem lineal (c : Columna) (k : Nat) : origen c k=inicio c+periodo c*k := by
  unfold origen inicio periodo
  rw [Nat.mul_add,Nat.add_assoc, Nat.mul_assoc]

theorem certificado {c : Columna} (v : correcta c=true) (k : Nat) :
    nueve (origen c k) c.j c.q := by
  intro f a
  let w:=dado c f
  have h : evalua c f w := of_decide_eq_true (List.all_eq_true.mp v f (List.mem_range.mpr a))
  obtain ⟨pos,menor,i,r,l,b,e,g,t,p,s,q⟩:=h
  have j:=Nat.mul_le_mul_right k e
  rw [lineal]
  refine ⟨w.y+2^w.d*w.salto*k,w.d,by omega,by omega,?_,?_,l,b,?_⟩
  · rw [Nat.add_mod,Nat.mul_mod _ k,g,i];simp
  · rw [Nat.add_mod,Nat.mul_mod _ k,t,r];omega
  rw [←p,Nat.mul_assoc,Nat.mul_assoc (2^c.j),
    (alzar w.d w.y (w.salto*k)).1,(alzar c.j (inicio c) (base c*k)).1,
    ←Nat.mul_assoc,←Nat.mul_assoc (3^peso c.j (inicio c)),s,q]

theorem prolonga {x j q : Nat} (e : nueve x j q) (k : Nat) : nueve x (j+k) q := by
  intro f h
  obtain ⟨y,d,p,menor,i,r,a,b,t⟩:=e f h
  exact ⟨y,d+k,p,menor,i,r,by omega,by omega,by rw [sumar,sumar (n:=x),t]⟩

theorem multiplo {x d y : Nat} (p : x%3=0) (h : iterar d y=x) :
    x≤y ∧ y%3=0 := by
  induction d generalizing y with
  | zero =>
    change y=x at h;omega
  | succ d ih =>
    have l:=ih (y:=T y) h
    unfold T at l
    split at l <;> omega

theorem exacta {c : Columna} (h : correcta c=true) (p : c.r%3=0) (j : c.j=1)
    (k : Nat) :
    (∃ y d, 0<y ∧ y<origen c k ∧ iterar d y=iterar 1 (origen c k)) ∧
    (∀ y d, y<origen c k → iterar d y≠origen c k) := by
  obtain ⟨y,d,a,b,_,_,_,_,e⟩:=certificado h k 0 (by decide)
  rw [j] at e
  refine ⟨⟨y,d,a,b,e⟩,?_⟩
  intro z t l q
  have s : origen c k%3=0 := by unfold origen;omega
  exact Nat.not_le_of_lt l (multiplo s q).1

#print axioms certificado
#print axioms prolonga
#print axioms exacta
end CodexBNueve
