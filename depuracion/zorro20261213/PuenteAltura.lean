/- Si todos los lados por agregar tocan la misma componente de partida,
   para descender por cualquiera de ellos basta uno solo. -/
import DestinoNuevo
namespace PuenteAltura
open Salidas TerminalesHuella ComponenteTerminal RedHuellas CambioAltura

variable {L H x y s u : Nat} {B : Nat → Prop}

inductive Agregar (L H : Nat) (B : Nat → Prop) : Nat → Nat → Prop where
  | base {x y : Nat} : Red L H x y → Agregar L H B x y
  | par {z s u : Nat} : B z → Hojas H z s → Hojas H z u → Agregar L H B s u
  | vuelta {x y : Nat} : Agregar L H B x y → Agregar L H B y x
  | unir {x y z : Nat} : Agregar L H B x y → Agregar L H B y z → Agregar L H B x z

def Toca (L H x z : Nat) := ∃ s, Hojas H z s ∧ Red L H x s

def Alcance (L H : Nat) (B : Nat → Prop) (x y : Nat) :=
  Red L H x y ∨ ∃ z s, B z ∧ Hojas H z s ∧ (s=y ∨ Red L H s y)

theorem llevar (a : Alcance L H B x s) (r : Red L H s u) : Alcance L H B x u := by
  rcases a with p|⟨z,t,q,t',rfl|b⟩
  · exact Or.inl (.unir p r)
  · exact Or.inr ⟨z,_,q,t',Or.inr r⟩
  exact Or.inr ⟨z,_,q,t',Or.inr (.unir b r)⟩

theorem constante (a : Agregar L H B s u) :
    Alcance L H B x s ↔ Alcance L H B x u := by
  induction a with
  | base r => exact ⟨fun p => llevar p r,fun p => llevar p r.vuelta⟩
  | par b p q =>
    exact ⟨fun _ => Or.inr ⟨_,_,b,q,Or.inl rfl⟩,fun _ => Or.inr ⟨_,_,b,p,Or.inl rfl⟩⟩
  | vuelta _ ih => exact ih.symm
  | unir _ _ ih ij => exact ih.trans ij

theorem propio (a : Admite L x) : Red L H x x := by
  obtain ⟨s,p⟩ := hay (admitePos a)
  have r : Red L H x s := fila a ⟨0,Nat.zero_le _,p⟩
  exact r.unir r.vuelta

theorem uno (a : Admite L x) (b : Admite L y) (d : ¬Red L H x y)
    (todos : ∀ z, B z → Toca L H x z) :
    Agregar L H B x y ↔ ∃ z, B z ∧ Toca L H y z := by
  constructor
  · intro r
    have f := (constante (x:=x) r).mp (Or.inl (propio a))
    obtain ⟨z,s,p,q,e⟩ := f.resolve_left d
    refine ⟨z,p,s,q,?_⟩
    rcases e with rfl|h
    · exact propio b
    exact h.vuelta
  rintro ⟨z,p,s,q,g⟩
  obtain ⟨u,w,r⟩ := todos z p
  exact .unir (.base r) (.unir (.par p w q) (.base g.vuelta))

end PuenteAltura
#print axioms PuenteAltura.constante
#print axioms PuenteAltura.uno
