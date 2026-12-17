/- Las ramas de bajada se vuelven a encontrar salvo una clase,
   donde se conserva un enlace entre dos hojas elegidas. -/
import FuenteTerminal
namespace BifurcacionTerminal
open Salidas VecinasPrefijo TerminalesHuella FechasTerminales InversaHuellas
open FuenteTerminal

def Coinciden (b c : Nat) := ∃ d, Ruta b d ∧ Ruta c d
def Especial (a b c : Nat) :=
  ∃ n, a=24*n+17 ∧ b=16*n+11 ∧ c=18*n+13

theorem volver {b c : Nat} (h : Coinciden b c) : Coinciden c b := by
  obtain ⟨d,v,w⟩ := h
  exact ⟨d,w,v⟩

theorem iguales {b c : Nat} (h : b=c) : Coinciden b c :=
  ⟨b,mismo _,h ▸ mismo b⟩

theorem parR {a b c : Nat} (p : a%2=0 ∧ b=a/2) (r : a%3=2 ∧ 3*c+1=2*a) :
    Coinciden b c := by
  by_cases h : c=1
  · exact iguales (by omega)
  exact ⟨b,mismo b,uno (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))⟩

theorem rd {a b c : Nat} (r : a%3=2 ∧ 3*b+1=2*a) (d : a>1 ∧ a%4=1 ∧ 4*c=3*a+1) :
    Coinciden b c ∨ Especial a b c := by
  let n := a/24
  rcases (show a=24*n+5 ∨ a=24*n+17 by unfold n; omega) with h|h
  · left
    have v : Ruta b (8*n+1) := by rw [show b=16*n+3 by omega]; exact uno (deTres n)
    have x : Ruta (8*n+1) (6*n+1) := by
      by_cases q : n=0
      · rw [q]; exact mismo _
      exact uno (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))
    have y : Ruta c (9*n+2) := uno (Or.inl ⟨by omega,by omega⟩)
    have z : Ruta (9*n+2) (6*n+1) := uno (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))
    exact ⟨_,unir v x,unir y z⟩
  exact Or.inr ⟨n,h,by omega,by omega⟩

def Vecina (a b : Nat) :=
  a>1 ∧ a%2=1 ∧ b=a/2 ∧ ∃ F, FinImpar a F ∧ F%4=1

theorem dv {a b c : Nat} (d : a>1 ∧ a%4=1 ∧ 4*b=3*a+1)
    (v : Vecina a c) : Coinciden b c := by
  obtain ⟨_,_,t,F,p,r⟩ := v
  have u : FinImpar a (3*(a/2+1)) := ⟨1,a/2+1,by omega,by omega,rfl⟩
  have := unico u p
  have y : Baja b (b/2) := Or.inl ⟨by omega,rfl⟩
  have z : Baja (b/2) (c/2) := Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
  exact ⟨_,unir (uno y) (uno z),uno (Or.inl ⟨by omega,rfl⟩)⟩

theorem rv {a b c : Nat} (r : a%3=2 ∧ 3*b+1=2*a)
    (v : Vecina a c) : Coinciden b c := by
  obtain ⟨_,_,t,p⟩ := v
  rw [show a=2*c+1 by omega] at p
  obtain ⟨F,q,h⟩ := mitad.mp p
  obtain ⟨e,w⟩ := mixto (a:=b) (by omega) q h
  exact ⟨_,uno e,uno w⟩

theorem dos {a b c : Nat} (p : Baja a b) (q : Baja a c) :
    Coinciden b c ∨ Especial a b c ∨ Especial a c b := by
  rcases p with p|p|p|p <;> rcases q with q|q|q|q
  · exact Or.inl (iguales (by omega))
  · omega
  · exact Or.inl (parR p q)
  · omega
  · omega
  · exact Or.inl (iguales (by omega))
  · rcases rd q p with h|h
    · exact Or.inl (volver h)
    exact Or.inr (Or.inr h)
  · exact Or.inl (dv p q)
  · exact Or.inl (volver (parR q p))
  · rcases rd p q with h|h
    · exact Or.inl h
    exact Or.inr (Or.inl h)
  · exact Or.inl (iguales (by omega))
  · exact Or.inl (rv p q)
  · omega
  · exact Or.inl (volver (dv q p))
  · exact Or.inl (volver (rv q p))
  · exact Or.inl (iguales (by omega))

#print axioms dos
end BifurcacionTerminal
