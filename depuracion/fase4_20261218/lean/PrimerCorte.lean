import Reinicios

/- El índice elegido sólo mira paridades. Si quedan a lo sumo dos
   estados, detecta cualquier cambio real, aunque no se conozcan
   las etiquetas y éstas puedan colapsar los dos estados. -/
namespace PrimerCorte
open Salidas Reinicios

abbrev Estado := Nat × Nat
def fila (a m t i : Nat) := a+m*(t+i)
def tabla (k a m t i : Nat) : Estado :=
  (peso k (fila a m t i),iterar k (fila a m t i))

def corte (e : Nat → Estado) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let i:=corte e n
    if i<n then i else if e n=e (n+1) then n+1 else n

def pocos (e : Nat → Estado) (n : Nat) :=
  ∀ i≤n, ∀ j≤n, ∀ k≤n, e i=e j ∨ e i=e k ∨ e j=e k

def respeta {α : Type} (e : Nat → Estado) (f : Nat → α) (n : Nat) :=
  ∀ i≤n, ∀ j≤n, e i=e j → f i=f j

theorem discrimina (e : Nat → Estado) (n : Nat) :
    (corte e n=n ∧ ∀ i≤n,e i=e 0) ∨
    (corte e n<n ∧ e (corte e n)≠e (corte e n+1)) := by
  induction n with
  | zero =>
    left
    exact ⟨rfl,fun i h=>by rw [show i=0 by omega]⟩
  | succ n ih =>
    rw [corte]
    rcases ih with ⟨a,b⟩|⟨a,b⟩
    · rw [a,ite_eq_right (by omega)]
      split
      next h =>
        left
        refine ⟨rfl,fun i p=>?_⟩
        by_cases c : i≤n
        · exact b i c
        rw [show i=n+1 by omega,←h,b n (by omega)]
      next h => exact Or.inr ⟨by omega,h⟩
    rw [ite_eq_left a]
    exact Or.inr ⟨by omega,b⟩

theorem detecta {α : Type} {e : Nat → Estado} {f : Nat → α} {n : Nat}
    (a : pocos e n) (b : respeta e f n) (c : ∃ i≤n,∃ j≤n,f i≠f j) :
    corte e n<n ∧ f (corte e n)≠f (corte e n+1) := by
  obtain ⟨i,h,j,g,p⟩:=c
  rcases discrimina e n with ⟨_,r⟩|⟨v,t⟩
  · exact False.elim (p (b i h j g ((r i h).trans (r j g).symm)))
  refine ⟨v,fun u=>p ?_⟩
  have q : ∀ l≤n,f l=f (corte e n):=by
    intro l d
    rcases a l d (corte e n) (by omega) (corte e n+1) (by omega) with x|x|x
    · exact b _ d _ (by omega) x
    · exact (b _ d _ (by omega) x).trans u.symm
    exact False.elim (t x)
  exact (q i h).trans (q j g).symm

theorem mueve (k a m t i q : Nat) :
    let e:=tabla k a m t i
    tabla k a m (t+2^k*q) i=(e.1,e.2+3^e.1*(m*q)) := by
  have h : fila a m (t+2^k*q) i=fila a m t i+2^k*(m*q) := by
    unfold fila
    rw [Nat.add_right_comm t,Nat.mul_add,Nat.mul_left_comm m (2^k),Nat.add_assoc]
  dsimp [tabla]
  rw [h,(alzar _ _ _).1,(alzar _ _ _).2]

theorem misma (k a m t i j q : Nat) :
    tabla k a m (t+2^k*q) i=tabla k a m (t+2^k*q) j ↔
    tabla k a m t i=tabla k a m t j := by
  rw [mueve,mueve]
  constructor
  · intro h
    have r:=Prod.mk.inj h
    have y:=r.2
    rw [r.1] at y
    exact Prod.ext r.1 (Nat.add_right_cancel y)
  intro h
  rw [h]

theorem periodico (k a m t q n : Nat) :
    corte (tabla k a m (t+2^k*q)) n = corte (tabla k a m t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [corte,corte]
    simp only [ih,misma]

theorem indice (k a m t q n b : Nat) :
    let u:=t+2^k*q
    u+(corte (tabla k a m u) n+b)=t+(corte (tabla k a m t) n+b)+2^k*q := by
  dsimp only
  rw [periodico,Nat.add_right_comm t]

#print axioms discrimina
#print axioms detecta
#print axioms misma
#print axioms periodico
#print axioms indice
end PrimerCorte
