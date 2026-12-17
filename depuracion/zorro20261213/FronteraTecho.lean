/- Un mínimo que baja por T tiene necesariamente una fuente cerrada
   en su componente. Se permite que la órbita salga del techo. -/
import TramoTecho
namespace FronteraTecho
open Salidas VecinasPrefijo TerminalesHuella PesoFlechas ListaTerminales
open TechoTerminal MinimosTecho TramoTecho

def ConFuente (M m : Nat) := ∃ s, Red M m s ∧ Cerrada M s
def Exceso (M m : Nat) := Minimo M m ∧ ¬ConFuente M m
variable {M m x y : Nat} {p q : Punto}

theorem frontera (u : Red M m p.1) (v : Avance libre p q) :
    Red M m q.1 ∨ ConFuente M m := by
  induction v with
  | cero => exact Or.inl u
  | uno => exact Or.inl u
  | @arco n s i a f =>
    by_cases z : 24*n+17≤M
    · have g := puente u f z
      exact Or.inl (ruta (z:=0) g (PrioridadR.selector _ (by omega : 0<18*n+13)).1).1
    exact Or.inr ⟨s,u,n,f,by omega⟩
  | suma _ _ ih ij =>
    rcases ih u with g|h
    · exact ij g
    exact Or.inr h

theorem permanente (u : Exceso M m) (j : Nat) : m≤iterar j m := by
  obtain ⟨a,b⟩ := u
  have g : 0<m := by have := a.1; omega
  have p : Red M m m := .base g a.2.1
  have y := (ruta (z:=0) p (PrioridadR.selector _ g).1).1
  have v := PeriodoTerminal.avanzar g 0 j
  have q := (frontera (p:=I m 0) y v).resolve_right b
  have w := a.2.2 _ q
  exact Nat.le_trans w (RelojFuente.limite (positivo g j) (PrioridadR.selector _ (positivo g j)).1)

theorem necesaria (u : Minimo M m) (p : iterar j m<m) : ConFuente M m := by
  apply Classical.byContradiction
  intro g
  exact Nat.not_lt_of_ge (permanente ⟨u,g⟩ j) p

end FronteraTecho
#print axioms FronteraTecho.frontera
#print axioms FronteraTecho.permanente
#print axioms FronteraTecho.necesaria
