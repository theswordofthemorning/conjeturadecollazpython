/- La ecuación de entrada se reduce a metas con término constante positivo. -/
import CuartoRacha
namespace MetasCuarto
open Salidas RachaDerecha DosTrasRacha PredecesorSalida CuartoRacha

def Uno (k A j : Nat) := ∃ d, j=d+5 ∧
    (iterar d A=18*k+2 ∨ iterar d A=54*k+8)
def Nueve (k A j G : Nat) := (∃ d, j=d+4 ∧ iterar d A=3*G+5) ∨
    (∃ d, j=d+5 ∧ (iterar d A=2*G+2 ∨ (G=81*k+21 ∧ iterar d A=54*k+14)))
def Trece (A j G : Nat) := ∃ d, j=d+4 ∧ iterar d A=9*G+11

def Metas (k s F G A j : Nat) :=
    (G%16=1 ∧ s=0 ∧ G=F ∧ F=81*k+21 ∧ k%16=12 ∧ Uno k A j) ∨
    (G%16=9 ∧ Nueve k A j G) ∨ (G%16=13 ∧ Trece A j G)

theorem cinco {k A j : Nat} (a : Sitio k A) (r : iterar j A%9=5) :
    ∃ n, j=n+2 ∧ iterar n A=4*iterar j A := by
  cases j with
  | zero => change A%9=5 at r; have := sitio a; omega
  | succ j =>
    have d := distinto a j
    have h : iterar j A=2*iterar (j+1) A := by
      rw [sumar j 1] at r ⊢
      change T (iterar j A)%9=5 at r
      change iterar j A=2*T (iterar j A)
      unfold T at r ⊢; split at r <;> split <;> omega
    obtain ⟨n,rfl,z⟩ := obligado a (by omega : iterar j A%3=1)
    exact ⟨n,rfl,by omega⟩

theorem recuperar {k A j : Nat} (a : Sitio k A) (p : 8*iterar j A=27*k+4) :
    Uno k A (j+1) := by
  obtain ⟨m,rfl,u⟩ := cinco a (by omega : iterar j A%9=5)
  have y : 2*iterar m A=27*k+4 := by omega
  cases m with
  | zero =>
    change 2*A=27*k+4 at y
    rcases a with ⟨l,t,x⟩|⟨l,t,x⟩ <;> omega
  | succ m =>
    rw [sumar m 1] at y
    change 2*T (iterar m A)=27*k+4 at y
    have z : iterar m A=9*k+1 ∨ iterar m A=27*k+4 := by unfold T at y; split at y <;> omega
    obtain ⟨n,rfl,x⟩ := obligado a (by omega : iterar m A%3=1)
    exact ⟨n,rfl,by omega⟩

theorem media {k s F G A j : Nat} (e : Rama k s F) (b : Escala F G)
    (a : Sitio k A) (r : G%3=0) (h : 2*iterar j A=G+1) :
    ∃ d, j=d+2 ∧ (iterar d A=2*G+2 ∨ (G=81*k+21 ∧ iterar d A=54*k+14)) := by
  cases j with
  | zero =>
    change 2*A=G+1 at h
    have := sitio a
    have := cero e b (by omega)
    rcases a with ⟨l,t,x⟩|⟨l,t,x⟩ <;> omega
  | succ j =>
    rw [sumar j 1] at h
    change 2*T (iterar j A)=G+1 at h
    have z : iterar j A=G+1 ∨ 3*iterar j A=G := by unfold T at h; split at h <;> omega
    rcases z with z|z
    · obtain ⟨n,rfl,t⟩ := obligado a (by omega : iterar j A%3=1)
      exact ⟨n,rfl,Or.inl (by omega)⟩
    have := distinto a j
    have y := cero e b (by omega)
    obtain ⟨n,rfl,t⟩ := obligado a (by omega : iterar j A%3=1)
    exact ⟨n,rfl,Or.inr (by omega)⟩

theorem nueve {k s F G A j : Nat} (e : Rama k s F) (b : Escala F G)
    (a : Sitio k A) (r : G%3=0) (p : 8*iterar j A=3*G+5) :
    Nueve k A (j+1) G := by
  obtain ⟨m,rfl,u⟩ := obligado a (by omega : iterar j A%3=1)
  have y : 4*iterar m A=3*G+5 := by omega
  cases m with
  | zero => change 4*A=3*G+5 at y; have := sitio a; omega
  | succ m =>
    rw [sumar m 1] at y
    change 4*T (iterar m A)=3*G+5 at y
    have z : 2*iterar m A=3*G+5 ∨ 2*iterar m A=G+1 := by unfold T at y; split at y <;> omega
    rcases z with z|z
    · obtain ⟨n,rfl,t⟩ := obligado a (by omega : iterar m A%3=1)
      exact Or.inl ⟨n,rfl,by omega⟩
    obtain ⟨n,rfl,t⟩ := media e b a r z
    exact Or.inr ⟨n,rfl,t⟩

theorem trece {k G A j : Nat} (a : Sitio k A) (r : G%3=0)
    (p : 8*iterar j A=9*G+11) : Trece A (j+1) G := by
  obtain ⟨m,rfl,u⟩ := obligado a (by omega : iterar j A%3=1)
  obtain ⟨d,rfl,v⟩ := cinco a (by omega : iterar m A%9=5)
  exact ⟨d,rfl,by omega⟩

theorem necesarias {k s F G A j : Nat} (e : Rama k s F) (b : Escala F G)
    (p : Entrada k A s j) : Metas k s F G A j := by
  have a := p.1
  have m := (final e).2.2.2
  have r : G%3=0 := by unfold Escala at b; omega
  obtain ⟨n,rfl,⟨f,h⟩|⟨f,h⟩|⟨f,h⟩⟩ := primera e b p
  · have := distinto a n
    obtain ⟨x,y,z⟩ := cero e b (by omega)
    exact Or.inl ⟨f,x,y,z,by omega,recuperar a (by omega)⟩
  · exact Or.inr (Or.inl ⟨f,nueve e b a r h⟩)
  exact Or.inr (Or.inr ⟨f,trece a r h⟩)

#print axioms necesarias
end MetasCuarto
