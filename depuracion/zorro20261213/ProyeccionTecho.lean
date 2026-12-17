/- Si la nueva flecha une dos vértices ya conectados, el nuevo
   techo conserva las conexiones anteriores entre vértices antiguos. -/
import PersistenciaTecho
namespace ProyeccionTecho
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal PrioridadR PesoFlechas
open TechoTerminal MinimosTecho TramoTecho

def Interna (M : Nat) := ∀ n s, 24*n+17=M+1 → Fuente n s → Red M s (18*n+13)
def Proyeccion (M x y : Nat) := inicial x=inicial y ∨ Red M (inicial x) (inicial y)
variable {M x y a n s : Nat} {p q : Punto}

theorem flechas (h : Interna M) (u : Avance (· ≤ M+1) p q) (g : Red M a p.1) :
    Red M a q.1 := by
  induction u with
  | cero => exact g
  | uno => exact g
  | @arco n s i b f =>
    have t : Red M a (18*n+13) := by
      by_cases e : 24*n+17≤M
      · exact puente g f e
      exact .unir g (h n s (by omega) f)
    exact (ruta (z:=0) t (selector _ (by omega : 0<18*n+13)).1).1
  | suma _ _ ih ij => exact ij (ih g)

theorem rama (h : Interna M) (g : 0<x) (q : x≤M+1) (u : Baja x y) :
    Red M (inicial x) (inicial y) := by
  have p := selector _ g
  have v := (ruta (z:=0) (.base g q) p.1).1
  have b := (limites v).2.2.1
  have w := RelojFuente.limite g p.1
  have l : inicial x≠x := by
    intro e
    have t := p.2
    rw [e] at t
    exact t y u
  have c : Cubre (· ≤ M+1) x := fun _ r => Nat.le_trans (RelojFuente.limite g r) q
  obtain ⟨j,r⟩ := PesoRamas.ruta g c (TerminalesHuella.uno u)
  exact flechas h (r.1 0) (.base b (by change inicial x≤M; omega))

theorem proyectar (h : Interna M) (u : Red (M+1) x y) : Proyeccion M x y := by
  induction u with
  | base => exact Or.inl rfl
  | baja g q u => exact Or.inr (rama h g q u)
  | vuelta _ ih =>
    rcases ih with e|p
    · exact Or.inl e.symm
    exact Or.inr (.vuelta p)
  | unir _ _ ih ij =>
    unfold Proyeccion at *
    rcases ih with e|p
    · rwa [e]
    rcases ij with e|q
    · rw [← e]; exact Or.inr p
    exact Or.inr (.unir p q)

theorem conservar (h : Interna M) (u : Red (M+1) x y) (b : x≤M) (l : y≤M) : Red M x y := by
  have w := limites u
  have g := (ruta (z:=0) (.base w.1 b) (selector _ w.1).1).1
  have r := (ruta (z:=0) (.base w.2.2.1 l) (selector _ w.2.2.1).1).1
  rcases proyectar h u with e|p
  · rw [e] at g
    exact .unir g (.vuelta r)
  exact .unir (.unir g p) (.vuelta r)

end ProyeccionTecho
#print axioms ProyeccionTecho.flechas
#print axioms ProyeccionTecho.conservar
