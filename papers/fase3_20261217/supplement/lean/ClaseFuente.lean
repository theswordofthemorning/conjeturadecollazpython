/- Clases de encuentro de T. Todas las fuentes ajenas a circuitos
   del emparejamiento en una misma clase salen de una raíz común. -/
import CadenaFuente
namespace ClaseFuente
open Salidas TechoTerminal MinimosTecho EmparejarFuente CadenaFuente
open CoberturaPrecio PersistenciaTecho VecinasPrefijo
open TresUnos (trans)
open SaltoTrece (vuelta)
variable {x y m k : Nat}

def Base (x m : Nat) := 0<m ∧ Copa.Junta x m ∧ ∀ a, 0<a → Copa.Junta x a → m≤a

theorem elegir (g : 0<x) : ∃ m, Base x m := by
  obtain ⟨m,⟨p,r⟩,h⟩ := OctavaDoble.primero (P:=fun a => 0<a ∧ Copa.Junta x a)
    (n:=x) ⟨g,0,0,rfl⟩
  exact ⟨m,p,r,fun a u v => Nat.le_of_not_lt fun b => h _ b ⟨u,v⟩⟩

theorem base (h : Base x m) (r : Copa.Junta x y) : Base y m :=
  ⟨h.1,trans (vuelta r) h.2.1,fun a g u => h.2.2 a g (trans r u)⟩

theorem una {s : Nat} (h : Base x m) (d : Base x s) : m=s :=
  Nat.le_antisymm (h.2.2 _ d.1 d.2.1) (d.2.2 _ h.1 h.2.1)

theorem llega (h : Base x m) : Copa.Llega x ↔ m=1 := by
  constructor
  · rintro ⟨i,t⟩
    have := h.2.2 1 (by decide) ⟨i,0,t⟩
    have := h.1
    omega
  rintro rfl
  exact (Copa.mismo_fin h.2.1).mpr ⟨0,rfl⟩

theorem inicio (h : Base x m) (v : 1<m) : Raiz m := by
  have b := base h h.2.1
  have p : Nodo m := by
    refine ⟨v,fun y t => ?_⟩
    have a := menor h.1 t
    exact Nat.not_le.mpr a.2.1 (b.2.2 y a.1 (VecinasPrefijo.junta t))
  exact (raiz p).mpr b.2.2

theorem clase (p : Pasos k x y) : Copa.Junta x y := by
  induction k generalizing x with
  | zero =>
    change x=y at p
    exact ⟨0,0,p⟩
  | succ i ih =>
    obtain ⟨_,a,t⟩ := p
    exact trans (encuentro a) (ih t)

theorem propaga (p : Pasos k x y) : Circular x ↔ Circular y := by
  induction k generalizing x with
  | zero => change x=y at p; rw [p]
  | succ i ih =>
    obtain ⟨_,a,t⟩ := p
    exact (circular a).trans (ih t)

theorem fuera (p : Raiz m) : ¬Circular m := by
  rintro ⟨_,u⟩
  obtain ⟨y,_,q⟩ := ultimo u
  exact p.2 y q

theorem estructura (p : Nodo x) (h : Base x m) :
    ¬Circular x ↔ 1<m ∧ Alcanza m x := by
  constructor
  · intro u
    have a := p.1
    obtain ⟨M,r⟩ := (libre (by omega) h.1).mpr h.2.1
    have t := clasificar p r (fun z f =>
      h.2.2 z (limites f).2.2.1 (trans h.2.1 (reunion f)))
    obtain ⟨k,b⟩ := t.resolve_right u
    refine ⟨?_,k,b⟩
    cases k with
    | zero => change m=x at b; omega
    | succ i =>
      obtain ⟨_,q,_⟩ := b
      exact (extremos q).1.1
  rintro ⟨d,k,b⟩ a
  exact fuera (inicio h d) ((propaga b).mpr a)

theorem circuito (p : Nodo x) (u : Copa.Llega x) : Circular x := by
  obtain ⟨m,h⟩ := elegir (by have := p.1; omega : 0<x)
  apply Classical.byContradiction
  intro d
  have := ((estructura p h).mp d).1
  have := (llega h).mp u
  omega

theorem equivalencia : (∀ x, 0<x → Copa.Llega x) ↔ ∀ x, Nodo x → Circular x := by
  constructor
  · exact fun g x p => circuito p (g x (by have := p.1; omega))
  intro u x g
  obtain ⟨m,h⟩ := elegir g
  apply (llega h).mpr
  by_cases v : 1<m
  · exact False.elim (fuera (inicio h v) (u m (inicio h v).1))
  have := h.1
  omega

end ClaseFuente
#print axioms ClaseFuente.inicio
#print axioms ClaseFuente.estructura
#print axioms ClaseFuente.circuito
#print axioms ClaseFuente.equivalencia
