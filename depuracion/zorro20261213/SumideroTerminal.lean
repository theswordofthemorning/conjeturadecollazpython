/- Una componente con un terminal sin flecha tiene una sola salida
   posible de la red. La unicidad no supone finitud de las órbitas. -/
import ComponenteTerminal
namespace SumideroTerminal
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal RedHuellas
open ComponenteTerminal

noncomputable def elegir (a : Nat) : Nat :=
  if g : 0<a then Classical.choose (hay g) else 0

theorem selector : Selector elegir := by
  intro a g
  unfold elegir
  rw [dif_pos g]
  exact Classical.choose_spec (hay g)

def SinFlecha (L H : Nat) (e : Nat → Nat) (s : Nat) :=
  ∀ t, ¬Flecha L H e s t

inductive Hacia (L H : Nat) (e : Nat → Nat) (s : Nat) : Nat → Prop where
  | fin : Hacia L H e s s
  | paso {a b : Nat} : Flecha L H e a b → Hacia L H e s b → Hacia L H e s a

variable {L H a b n x s t : Nat} {e : Nat → Nat}

theorem ausencia (e : Nat → Nat) (p : Fuente n s) :
    SinFlecha L H e s ↔ ¬Usado L H (24*n+17) := by
  constructor
  · intro h u
    exact h _ ⟨n,u,p,rfl⟩
  rintro h _ ⟨m,u,q,_⟩
  exact h ((indice q p) ▸ u)

theorem uno (e : Nat → Nat) : SinFlecha L H e 1 := by
  rintro _ ⟨n,_,p,_⟩
  have := (valor p).2
  omega

theorem constante (p : SinFlecha L H e s) : Respeta L H e (Hacia L H e s) := by
  intro a b h
  constructor
  · intro r
    cases r with
    | fin => exact False.elim (p b h)
    | paso g v =>
      rw [ComponenteTerminal.unica h g]
      exact v
  exact Hacia.paso h

theorem orientada (f : Selector e) (u : 0<s) (h : Terminal s) (p : SinFlecha L H e s)
    (q : Red L H a s) : Hacia L H e s (e a) := by
  have c := red f (constante p) q
  rw [fija f u h] at c
  exact c.mpr .fin

theorem unica (f : Selector e) (g : 0<s) (h : Terminal s) (p : SinFlecha L H e s)
    (u : 0<t) (v : Terminal t) (r : SinFlecha L H e t) (q : Red L H s t) : s=t := by
  have c := orientada f g h p q.vuelta
  rw [fija f u v] at c
  cases c with
  | fin => rfl
  | paso a _ => exact False.elim (r _ a)

theorem ruta (f : Selector e) (p : Hacia L H e s a) (q : Red L H x a) :
    Red L H x s := by
  induction p with
  | fin => exact q
  | paso u _ ih => exact ih (.unir q (enlace f u))

theorem reconoce (f : Selector e) (u : Admite L x) (g : 0<s) (h : Terminal s)
    (p : SinFlecha L H e s) :
    Red L H x s ↔ Hacia L H e s (e x) := by
  refine ⟨orientada f g h p,fun r => ruta f r ?_⟩
  obtain ⟨k,w,i⟩ := u
  exact .hoja w i ⟨0,Nat.zero_le _,f _ (positivoLado i)⟩

#print axioms selector
#print axioms ausencia
#print axioms unica
#print axioms reconoce
end SumideroTerminal
