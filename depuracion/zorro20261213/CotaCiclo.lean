/- Cota de toda la órbita y residuos de los picos que superan
   la altura 36n+26. -/
import PicosTecho
namespace CotaCiclo
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal PrioridadR TechoTerminal
open MinimosTecho TramoTecho FronteraTecho PersistenciaTecho NacimientoTecho PicosTecho
variable {x y F n m k : Nat}

theorem dentro (r : Red (24*n+17) m (inicial x)) (g : 0<x) (l : x≤24*n+17) :
    Red (24*n+17) m x :=
  .unir r (.vuelta (ruta (z:=0) (.base g l) (selector _ g).1).1)

theorem especial (u : Exceso (24*n+17) m) (i : k≤n)
    (r : Red (24*n+17) m (inicial (27*k+20))) : Admite n (27*k+20) := by
  rw [inversa (b:=18*k+13) (by omega) (by omega)] at r
  have q := dentro r (by omega) (by omega)
  exact Or.inl fun _ p => interior u q (FuenteTerminal.conservar p (by omega))

theorem siguiente (u : Exceso (24*n+17) m) (g : 0<x) (a : Admite n x)
    (r : Red (24*n+17) m (inicial (T x))) : Admite n (T x) := by
  rcases a with h|⟨k,i,rfl⟩
  · by_cases e : x%2=0
    · have w := h _ (par e)
      have b : T x=x/2 := by unfold T; rw [if_pos e]
      rcases w with l|⟨c,l⟩|⟨k,i,v⟩
      · exact Or.inl fun _ p => interior u (dentro r (positivo g 1) (by omega)) p
      · left
        intro F p
        have y := unico p (par (by omega))
        exact Or.inl (by omega)
      exact Or.inr ⟨k,i,by omega⟩
    exact Or.inl fun _ p => h _ (FuenteTerminal.conservar p (by unfold T; split <;> omega))
  rw [show T (54*k+40)=27*k+20 by unfold T; split <;> omega] at r ⊢
  exact especial u i r

theorem todos (u : Exceso (24*n+17) m) (j : Nat) : Admite n (iterar j m) := by
  have y := u.1.1
  have g : 0<m := by omega
  induction j with
  | zero => exact Or.inl fun _ p => interior u (.base g u.1.2.1) p
  | succ j ih =>
    rw [sumar j 1]
    have t := imagen u (j+1)
    rw [sumar j 1] at t
    exact siguiente u (positivo g j) ih t

theorem marca (h : Cierre n) (j : Nat) : Admite n (iterar j (27*n+20)) := by
  obtain ⟨s,f,p⟩ := h
  obtain ⟨m,u,q⟩ := nace f p rfl
  obtain ⟨i,r⟩ := VisitaTerminal.comun f (by omega : 24*n+16<24*n+17) (.vuelta q)
  have a := todos u.1 (i+j)
  rwa [sumar i,r] at a

theorem altura (g : Admite n x) : x≤108*n+80 := by
  rcases g with r|⟨k,i,e⟩
  · obtain ⟨F,p,_⟩ := existe x
    have b : x+1≤F := by
      obtain ⟨j,a,e,_,rfl⟩ := p
      rw [e]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    rcases r _ p with v|v|⟨k,i,e⟩ <;> omega
  omega

theorem pico (h : Admite n x) (o : x%2=1) (e : T x%2=0) (a : 36*n+26<T x) :
    (T x%36=8 ∧ T x≤54*n+40) ∨ ∃ k, k≤n ∧ T x=108*k+80 := by
  rcases h with r|⟨k,i,t⟩
  · have b := r _ (FuenteTerminal.conservar (par e) (by unfold T; split <;> omega))
    rcases b with v|⟨v,w⟩|⟨k,i,t⟩
    · omega
    · exact Or.inl ⟨by omega,by omega⟩
    exact Or.inr ⟨k,i,by omega⟩
  omega

theorem tope (h : Cierre n) (j : Nat) : iterar j (27*n+20)≤4*(27*n+20) := by
  have := altura (marca h j)
  omega

end CotaCiclo
#print axioms CotaCiclo.todos
#print axioms CotaCiclo.marca
#print axioms CotaCiclo.pico
#print axioms CotaCiclo.tope
