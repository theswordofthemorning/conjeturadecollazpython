/- Una componente sin 1 ni fuente cerrada equivale, al variar el
   techo, a un ciclo ordinario que no contiene a 1. -/
import InvarianteTecho
namespace CicloTecho
open Salidas VecinasPrefijo TerminalesHuella TechoTerminal MinimosTecho EtiquetasTecho
open FronteraTecho InvarianteTecho

def Ciclo (x d : Nat) := 0<d ∧ iterar d x=x ∧ ∀ i, 1<iterar i x
variable {M m s x y d c : Nat}

theorem misma (a : Usa M m x c) (b : Usa M m y c) : x=y := by
  obtain ⟨p,i,h,u,rfl,rfl⟩ := a
  obtain ⟨q,j,g,v,rfl,z⟩ := b
  obtain ⟨l,w⟩ := (limites h).2.2
  obtain ⟨a,b⟩ := (limites g).2.2
  obtain ⟨rfl,rfl⟩ := igual a b v l w u z
  rfl

theorem repite (u : Exceso M m) :
    ∃ i j, i<j ∧ j≤3*M+2 ∧ iterar i m=iterar j m := by
  have h (i : Nat) := asigna (todos u i)
  let f (i : Nat) := Classical.choose (h i)
  have g (i : Nat) : Usa M m (iterar i m) (f i) := Classical.choose_spec (h i)
  apply Classical.byContradiction
  intro e
  have b := Franjas.palomar (m:=3*M+3) (n:=3*M+2) f (fun i _ => tope (g i)) (by
    intro i j a b r
    have t := g i
    rw [r] at t
    exact e ⟨i,j,a,by omega,misma t (g j)⟩)
  omega

theorem ciclo (u : Exceso M m) :
    ∃ i d, i+d≤3*M+2 ∧ Ciclo (iterar i m) d := by
  obtain ⟨i,j,b,w,t⟩ := repite u
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt b)
  rw [sumar] at t
  refine ⟨i,l,w,by omega,t.symm,?_⟩
  intro q
  rw [← sumar]
  exact Nat.lt_of_lt_of_le u.1.1 (permanente u _)

theorem mismoFin (p : Red M x y) : Copa.Llega x ↔ Copa.Llega y := by
  induction p with
  | base => exact Iff.rfl
  | baja _ _ g => exact Copa.mismo_fin (junta g)
  | vuelta _ ih => exact ih.symm
  | unir _ _ ih ij => exact ih.trans ij

theorem minimo (p : Red M x y) (g : ¬Copa.Llega x) :
    ∃ m, Red M x m ∧ Minimo M m := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases e : ∃ z, Red M y z ∧ z<y
    · obtain ⟨z,h,b⟩ := e
      exact ih _ b (.unir p h)
    have a := limites p
    have v : y≠1 := by
      intro b
      subst y
      exact g ((mismoFin p).mpr ⟨0,rfl⟩)
    exact ⟨y,p,by omega,by omega,fun z h => Nat.le_of_not_lt (fun t => e ⟨z,h,t⟩)⟩

theorem acota (p : Ciclo x d) : ∃ M, ∀ i, iterar i x≤M := by
  have q (n : Nat) : ∃ M, ∀ i, i≤n → iterar i x≤M := by
    induction n with
    | zero => exact ⟨x,fun i b => by rw [show i=0 by omega]; exact Nat.le_refl _⟩
    | succ n ih =>
      obtain ⟨M,h⟩ := ih
      refine ⟨M+iterar (n+1) x,?_⟩
      intro i g
      by_cases b : i=n+1
      · subst i; omega
      have := h i (by omega)
      omega
  obtain ⟨M,h⟩ := q d
  refine ⟨M,?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases b : i≤d
    · exact h i b
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d≤i)
    have := p.1
    rw [sumar,p.2.1]
    exact ih j (by omega)

theorem extra (p : Ciclo x d) (b : ∀ i, iterar i x≤M) :
    ∃ m, Red M x m ∧ Exceso M m := by
  have g : 1<x := p.2.2 0
  have u : x≤M := b 0
  have y : ¬Copa.Llega x := by
    rintro ⟨j,a⟩
    have := p.2.2 j
    omega
  obtain ⟨m,h,v⟩ := minimo (.base (by omega : 0<x) u) y
  refine ⟨m,h,v,?_⟩
  rintro ⟨s,r,n,f,z⟩
  obtain ⟨j,t⟩ := VisitaTerminal.comun f z (.vuelta (.unir h r))
  have := b j
  omega

theorem equivalencia : (∃ M m, Exceso M m) ↔ ∃ x d, Ciclo x d := by
  constructor
  · rintro ⟨_,_,u⟩
    obtain ⟨_,_,_,p⟩ := ciclo u
    exact ⟨_,_,p⟩
  rintro ⟨x,d,p⟩
  obtain ⟨M,h⟩ := acota p
  obtain ⟨m,_,e⟩ := extra p h
  exact ⟨M,m,e⟩

end CicloTecho
#print axioms CicloTecho.repite
#print axioms CicloTecho.ciclo
#print axioms CicloTecho.extra
#print axioms CicloTecho.equivalencia
