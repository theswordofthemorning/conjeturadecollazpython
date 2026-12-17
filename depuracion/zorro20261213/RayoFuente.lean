/- Una cadena infinita sin repetición en el emparejamiento
   caracteriza a las clases sin repetición en la órbita ordinaria. -/
import FinFuente
namespace RayoFuente
open Salidas EmparejarFuente CadenaFuente ClaseFuente FinFuente
open TresUnos (trans)
open SaltoTrece (vuelta)
variable {x y z m i j : Nat} {f : Nat → Nat}

def Rayo (f : Nat → Nat) := (∀ i, Par (f i) (f (i+1))) ∧
    ∀ i j, i<j → f i≠f j

theorem fija (p : Pasos i x y) (q : Pasos i x z) : y=z := by
  have := quitar p q (Nat.le_refl _)
  rw [Nat.sub_self] at this
  exact this

theorem tramo (h : Rayo f) (i : Nat) : Pasos i (f 0) (f i) := by
  induction i with
  | zero => rfl
  | succ i ih => exact unir ih (uno (h.1 i))

theorem abierto (h : Rayo f) : ¬Circular (f 0) := by
  rintro ⟨k,t⟩
  exact h.2 0 _ (by omega : 0<k+1) (fija t (tramo h (k+1)))

theorem corto (p : Pasos i m y) (u : Extremo y) (q : Pasos j m x) : j≤i := by
  apply Nat.le_of_not_lt
  intro e
  have a := quitar p q (by omega)
  rw [show j-i=j-i-1+1 by omega] at a
  obtain ⟨z,t,_⟩ := a
  exact u.2 z t

theorem ordinaria (h : Rayo f) : ¬Vuelve (f 0) := by
  have p := (extremos (h.1 0)).1
  obtain ⟨m,b⟩ := elegir (by have := p.1; omega : 0<f 0)
  obtain ⟨u,i,t⟩ := (estructura p b).mp (abierto h)
  intro v
  rcases (criterio (by have := p.1; omega : 0<f 0)).mp v with l|⟨y,e,q⟩
  · have := (llega b).mp l
    omega
  obtain ⟨_,k,a⟩ := camino e (base b q)
  have := corto a e (unir t (tramo h (k+1)))
  omega

theorem larga (p : Nodo m) (u : ¬Acaba m) (i : Nat) :
    ∃ y, Pasos i m y ∧ Nodo y := by
  induction i with
  | zero => exact ⟨m,rfl,p⟩
  | succ i ih =>
    obtain ⟨y,a,b⟩ := ih
    have s : ∃ z, Par y z := by
      apply Classical.byContradiction
      intro v
      exact u ⟨y,⟨b,fun z r => v ⟨z,r⟩⟩,clase a⟩
    obtain ⟨z,t⟩ := s
    exact ⟨z,unir a (uno t),(extremos t).2⟩

theorem construir (p : Raiz m) (u : ¬Acaba m) :
    ∃ f, f 0=m ∧ Rayo f := by
  have w := larga p.1 u
  let f i := Classical.choose (w i)
  have t (i : Nat) : Pasos i m (f i) := (Classical.choose_spec (w i)).1
  refine ⟨f,Eq.symm (t 0),?_,?_⟩
  · intro i
    obtain ⟨y,a,b⟩ := ultimo (t (i+1))
    rw [fija (t i) a]
    exact b
  intro i j e s
  have a := t i
  rw [s] at a
  exact fuera p ((propaga a).mpr (repetir a (t j) e))

theorem equivalencia (g : 0<x) (b : Base x m) :
    ¬Vuelve x ↔ ∃ f, f 0=m ∧ Rayo f := by
  constructor
  · intro u
    have p : ¬Copa.Llega x := fun t => u ((criterio g).mpr (.inl t))
    have a : 1<m := by
      have := b.1
      have d : m≠1 := fun e => p ((llega b).mpr e)
      omega
    apply construir (inicio b a)
    rintro ⟨y,v,q⟩
    exact u ((criterio g).mpr (.inr ⟨y,v,trans b.2.1 q⟩))
  rintro ⟨f,rfl,h⟩ v
  apply ordinaria h
  have d := b.1
  apply (criterio d).mpr
  rcases (criterio g).mp v with l|⟨y,t,z⟩
  · exact .inl ((Copa.mismo_fin b.2.1).mp l)
  exact .inr ⟨y,t,trans (vuelta b.2.1) z⟩

end RayoFuente
#print axioms RayoFuente.corto
#print axioms RayoFuente.ordinaria
#print axioms RayoFuente.construir
#print axioms RayoFuente.equivalencia
