/- Restricciones sobre las rachas impares en una componente que
   acaba de producir un exceso bajo 24n+17. -/
import CierreTecho
namespace PicosTecho
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal PrioridadR TechoTerminal
open MinimosTecho TramoTecho FronteraTecho PersistenciaTecho

def Regla (n F : Nat) :=
  F≤36*n+27 ∨ (F%36=9 ∧ F≤54*n+41) ∨ ∃ k, k≤n ∧ F=108*k+81

def Admite (n x : Nat) :=
  (∀ F, FinImpar x F → Regla n F) ∨ ∃ k, k≤n ∧ x=54*k+40

variable {x y a b F G n m k : Nat}

theorem fijo (g : a%4=3) (p : FinImpar a F) (v : F%4=3)
    (u : Exceso (24*n+17) m) (r : Red (24*n+17) m a) :
    ∃ k, k≤n ∧ F=36*k+27 := by
  have h := selector _ (limites r).2.2.1
  have q := (ruta (z:=0) r h.1).1
  have w := u.1.2.2 _ q
  have y := u.1.1
  obtain ⟨k,t⟩ := corresponde (by omega) h.2 (by omega)
  have d := unico (mantener g p v h).1 (valor t).1
  have l : 24*k+17≤24*n+17 := Nat.le_of_not_lt fun z => u.2 ⟨_,q,k,t,z⟩
  exact ⟨k,by omega,d⟩

theorem par (e : x%2=0) : FinImpar x (x+1) := ⟨0,x+1,by simp,by omega,by simp⟩

theorem corta (e : x%4=1) : FinImpar x (3*((x+1)/2)) :=
  ⟨1,(x+1)/2,by omega,by omega,rfl⟩

theorem dividir (g : a%4=3) (p : FinImpar a F) (v : F%4=1) :
    ∃ G, FinImpar (a/2) G ∧ G%4=3 ∧ F=3*G := by
  obtain ⟨r,t,e,o,rfl⟩ := p
  cases r with
  | zero => omega
  | succ r =>
    rw [Nat.pow_succ',Nat.mul_assoc] at e v ⊢
    exact ⟨3^r*t,⟨r,t,by omega,o,rfl⟩,by omega,rfl⟩

theorem interior (u : Exceso (24*n+17) m) (r : Red (24*n+17) m a)
    (p : FinImpar a F) : Regla n F := by
  have q := (limites r).2.2.2
  by_cases e : a%2=0
  · have := unico p (par e)
    exact Or.inl (by omega)
  by_cases b : a%4=1
  · have := unico p (corta b)
    exact Or.inl (by omega)
  have h : a%4=3 := by omega
  obtain ⟨G,f,o⟩ := existe a
  have := unico p f
  by_cases l : F%4=3
  · obtain ⟨k,i,d⟩ := fijo h p l u r
    exact Or.inl (by omega)
  have w : F%4=1 := by omega
  obtain ⟨B,t,v,z⟩ := dividir h p w
  by_cases c : a/2%4=1
  · have := unico t (corta c)
    exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  have d : Baja a (a/2) := Or.inr (Or.inr (Or.inr ⟨by omega,by omega,rfl,F,p,w⟩))
  obtain ⟨k,i,j⟩ := fijo (by omega) t v u (baja r d)
  exact Or.inr (Or.inr ⟨k,i,by omega⟩)

end PicosTecho
#print axioms PicosTecho.fijo
#print axioms PicosTecho.interior
