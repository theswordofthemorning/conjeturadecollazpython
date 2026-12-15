/- Leer cualquier sucesión finita de paridades a partir del corte 16.
   Se construye el resto de la progresión bit a bit. -/
import CreceDos
namespace RamaImpar.Dos
open Salidas Reinicios
set_option maxHeartbeats 2600000
attribute [local irreducible] iterar peso T

def Lee (n L : Nat) (f : Nat → Nat) : Prop :=
  ∀ i, i<L → iterar (16+i) n%2=f i

theorem siguiente (h n a : Nat) (l : a<2) :
    ∃ e, e<2 ∧ ∀ t, iterar h (n+9*2^h*(e+2*t))%2=a := by
  have r := imparTres (peso h n+2)
  by_cases b : iterar h n%2=a
  · refine ⟨0,by decide,fun t => ?_⟩
    rw [(alzarNueve h n _).1,Nat.add_mod,Nat.mul_mod,r]
    omega
  · refine ⟨1,by decide,fun t => ?_⟩
    rw [(alzarNueve h n _).1,Nat.add_mod,Nat.mul_mod,r]
    omega

theorem progresion (r L : Nat) (f : Nat → Nat) (a : ∀ i, i<L → f i<2) :
    ∃ x, x<9*2^(16+L) ∧ ∀ t, (x+9*2^(16+L)*t)%589824=r%589824 ∧
      Lee (x+9*2^(16+L)*t) L f := by
  induction L with
  | zero =>
    refine ⟨r%589824,by omega,fun t => ⟨by omega,fun i l => by omega⟩⟩
  | succ L ih =>
    obtain ⟨x,b,g⟩ := ih (fun i l => a i (by omega))
    obtain ⟨e,l,c⟩ := siguiente (16+L) x (f L) (a L (by omega))
    rw [←Nat.add_assoc,Nat.pow_succ,←Nat.mul_assoc]
    let M := 9*2^(16+L)
    refine ⟨x+M*e,?_,?_⟩
    · rcases show e=0 ∨ e=1 by omega with rfl|rfl <;> simp only [Nat.mul_zero,Nat.mul_one] <;> omega
    intro t
    rw [Nat.add_assoc, Nat.mul_assoc M 2 t, ←Nat.mul_add]
    refine ⟨(g _).1,?_⟩
    intro i h
    by_cases y : i=L
    · subst i; exact c t
    exact (g _).2 i (by omega)

def Admisible (L : Nat) (f : Nat → Nat) : Prop :=
  (∀ i, i<L → f i<2) ∧ ∀ i, i<L → f i=0 → 0<i ∧ ∀ j, j<i → f j=0 → j+3≤i

theorem separaLectura {n L : Nat} {f : Nat → Nat} (l : Lee n L f) (a : Admisible L f) :
    Separados n (16+L) := by
  intro i gi hi pi
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le gi
  obtain ⟨p,b⟩ := a.2 i (by omega) ((l i (by omega)).symm.trans pi)
  refine ⟨by omega,?_⟩
  intro j gj hj pj
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le gj
  have := b j (by omega) ((l j (by omega)).symm.trans pj)
  omega

theorem familia {r L : Nat} {f : Nat → Nat} (p : r%589824 ∈ QuinceMenos.pendientes)
    (a : Admisible L f) :
    ∃ x, x<9*2^(16+L) ∧ ∀ t, let n := x+9*2^(16+L)*t
                             n%589824=r%589824 ∧ Lee n L f ∧
                             ∀ h, 16<h → h≤16+L → Falla n h := by
  obtain ⟨x,b,g⟩ := progresion r L f a.1
  refine ⟨x,b,fun t => ?_⟩
  obtain ⟨e,l⟩ := g t
  exact ⟨e,l,prefijoVariable (e.symm ▸ p) (separaLectura l a)⟩

#print axioms progresion
#print axioms separaLectura
#print axioms familia
end RamaImpar.Dos
