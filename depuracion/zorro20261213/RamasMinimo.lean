/- Una bajada preferida deja como máximo una hoja aparte.
   La excepción procede de una previa en cero o en uno. -/
import PisoMinimo
namespace PisoMinimo
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal PlazoHojas
open SelectorFinal (Vertical)
open VisitaFuente (Previa)
variable {v a b s n : Nat}

def Todas (a b : Nat) := ∀ t, Hoja a t → Hoja b t
def Sencilla (a : Nat) := ∃ s, ∀ t, Hoja a t → t=s
def Rama (a b : Nat) :=
  a%3=2 ∧ b%3=1 ∧ (2*b=a ∨ b%2=1 ∨ ∃ n, a=72*n+53 ∧ b=54*n+40) ∧
    ∃ s, ∀ t, Hoja a t → t=s ∨ Hoja b t

theorem hueco (u : 0<v) (r : Respeta v a) (g : 0<a)
    (h : Hoja a s) (l : ¬Hoja b s) (c : 0<b) (j : Nat)
    (d : limite a=limite b+j) (e : iterar j a=b) :
    ∃ n i, i<j ∧ Previa n (iterar i a) ∧ Fuente n s := by
  have o := (cota g (Classical.choose_spec h.1)).1
  obtain ⟨n,p⟩ := corresponde o h.2 (distinto u r h)
  obtain ⟨i,t,q⟩ := necesaria g p h
  refine ⟨n,i,?_,q,p⟩
  apply Nat.lt_of_not_ge
  intro y
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le y
  rw [sumar,e] at q
  exact l (suficiente c p ⟨k,by omega,q⟩)

theorem parte (u : 0<v) (r : Respeta v a) (g : 0<a)
    (p : Baja a b) (j : Nat) (l : limite a=limite b+j) (e : iterar j a=b)
    (d : (j=1 ∧ a=2*b) ∨ (j=2 ∧ a%4=1 ∧ 4*b=3*a+1)) :
    Todas a b ∨ Rama a b := by
  have c := (menor g p).1
  have f : ∀ t, Hoja a t → ¬Hoja b t → ∃ n, Fuente n t ∧
      ((j=1 ∧ Previa n a) ∨ (j=2 ∧ Previa n (T a))) := by
    intro t h z
    obtain ⟨n,i,q,w,y⟩ := hueco u r g h z c j l e
    refine ⟨n,y,?_⟩
    rcases d with d|d
    · rw [show i=0 by omega] at w
      exact .inl ⟨d.1,w⟩
    have : i≠0 := by
      rintro rfl
      exact VisitaFuente.imparLibre (by omega : a%2=1) n w
    rw [show i=1 by omega] at w
    exact .inr ⟨d.1,w⟩
  by_cases z : ∃ s, Hoja a s ∧ ¬Hoja b s
  · obtain ⟨s,w,o⟩ := z
    obtain ⟨n,y,q⟩ := f s w o
    have k : j=2 → T a=2*b := by
      intro h
      exact Salidas.paso _ (by omega)
    right
    have h : a%3=2 ∧ b%3=1 ∧ (2*b=a ∨ b%2=1 ∨ ∃ n, a=72*n+53 ∧ b=54*n+40) := by
      unfold Previa at q
      rcases q with ⟨j1,q⟩|⟨j2,q⟩
      · exact ⟨by omega,by omega,.inl (by omega)⟩
      have := k j2
      rcases q with q|q
      · exact ⟨by omega,by omega,.inr (.inl (by omega))⟩
      exact ⟨by omega,by omega,.inr (.inr ⟨n,by omega,by omega⟩)⟩
    refine ⟨h.1,h.2.1,h.2.2,s,?_⟩
    intro t i
    by_cases x : Hoja b t
    · exact .inr x
    obtain ⟨m,p',o'⟩ := f t i x
    have : m=n := by
      clear h
      rcases q with ⟨j1,q⟩|⟨j2,q⟩ <;> rcases o' with ⟨e1,f1⟩|⟨e2,f2⟩ <;> try omega
      · unfold Previa at q f1
        omega
      unfold Previa at q f2
      omega
    subst m
    exact .inl (unica p' y)
  exact .inl (fun t h => Classical.byContradiction fun y => z ⟨t,h,y⟩)


theorem bajar (u : 0<v) (r : Respeta v a) (g : 0<a) :
    Sencilla a ∨ ∃ b, Baja a b ∧ (Todas a b ∨ Rama a b) := by
  by_cases w : a=1
  · have := piso g r
    omega
  by_cases p : a%2=0
  · have e : T a=a/2 := Salidas.paso _ (by omega)
    have q : Baja a (T a) := .inl ⟨p,e⟩
    exact .inr ⟨T a,q,parte u r g q 1 (par g p) rfl (.inl ⟨rfl,by omega⟩)⟩
  by_cases h : a%4=1
  · let b := (3*a+1)/4
    have q : Baja a b := .inr (.inl ⟨by omega,h,by unfold b; omega⟩)
    have e : iterar 2 a=b := by
      change T (T a)=b
      unfold T b
      split <;> split <;> omega
    exact .inr ⟨b,q,parte u r g q 2 (doble (by omega) h) e
      (.inr ⟨rfl,h,by unfold b; omega⟩)⟩
  by_cases f : Vertical a
  · let b := a/2
    have y : a=2*b+1 := by unfold b; omega
    have q : Baja a b := .inr (.inr (.inr ⟨by omega,by omega,rfl,f⟩))
    obtain ⟨l,_,_⟩ := menor g q
    refine .inr ⟨b,q,.inl ?_⟩
    intro s z
    have o := (cota g (Classical.choose_spec z.1)).1
    obtain ⟨n,k⟩ := corresponde o z.2 (distinto u r z)
    obtain ⟨i,t,e⟩ := necesaria g k z
    rw [y] at t e f
    rw [vertical (by omega : b%2=1) f] at t
    obtain ⟨F,m,j⟩ := InversaHuellas.mitad.mp f
    cases i with
    | zero => exact False.elim (VisitaFuente.imparLibre (by omega : (2*b+1)%2=1) n e)
    | succ i => exact suficiente l k ⟨i,by omega,(todas m j).mp e⟩
  obtain ⟨F,z,k⟩ := VecinasPrefijo.existe a
  have m : F%4=3 := by
    have : F%4≠1 := fun i => f ⟨F,z,i⟩
    omega
  have c : a%4=3 := by omega
  obtain ⟨s,t⟩ := hay g
  exact .inl ⟨s,fun _ q =>
    mismoValor q.2 t.2 (mantener c z m q).1 (mantener c z m t).1⟩

end PisoMinimo

#print axioms PisoMinimo.parte
#print axioms PisoMinimo.bajar
