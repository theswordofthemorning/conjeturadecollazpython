/- Desde x_l hasta la primera vuelta a 2 módulo nueve.
   En las clases elegidas la fecha se lee en el reloj de la fuente. -/
import MaximoFuente
namespace RetornoElegido
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal IndiceTerminal RelojFuente

def Tramo (l j r : Nat) : Prop := ∃ u, 9*l+3=2^r*u ∧ u%2=1 ∧
  (3^r*u=4*(9*j+2)+1 ∨ 3*(3^r*u)=4*(9*j+2)+1)

def Primero (l j t : Nat) : Prop :=
  0<t ∧ iterar t (9*l+2)=9*j+2 ∧
    ∀ i, 0<i → i<t → iterar i (9*l+2)%9≠2

variable {l j r s d n i t b m u : Nat}

theorem prefijo (p : 9*l+3=2^r*u) (g : 0<i) (q : i≤r) :
    iterar i (9*l+2)%9≠2 := by
  have y := TerminalesHuella.tres (n:=r) (u:=u) (by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le q
  rw [Nat.pow_add,Nat.mul_assoc] at p
  have e := Triangulo.racha i (9*l+2) (2^v*u) p
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  rw [Nat.pow_succ',Nat.mul_assoc,show u=3*(u/3) by omega,
      Nat.mul_left_comm (2^v) 3,Nat.mul_left_comm (3^w) 3] at e
  omega

theorem primero (p : Tramo l j r) : Primero l j (r+2) := by
  obtain ⟨u,h,o,b⟩ := p
  have e := Triangulo.racha r (9*l+2) u h
  have w : 3^r*u%2=1 := by rw [Nat.mul_mod,Nat.pow_mod,o];simp
  refine ⟨by omega,?_,?_⟩
  · rw [sumar r 2]
    exact Triangulo.fin (by omega)
  intro i g q
  by_cases v : i≤r
  · exact prefijo h g v
  rw [show i=r+1 by omega,sumar r 1]
  change T (iterar r (9*l+2))%9≠2
  unfold T
  split <;> omega

theorem univoco (p : Primero l j t) (q : Primero l m b) : t=b ∧ j=m := by
  have e : t=b := by
    rcases Nat.lt_trichotomy t b with h|h|h
    · have := q.2.2 t p.1 h
      have := p.2.1
      omega
    · exact h
    have := p.2.2 b q.1 h
    have := q.2.1
    omega
  subst b
  have := p.2.1
  have := q.2.1
  omega

theorem elegido (q : Indice s l) (p : Reloj s n d) :
    (s=3*l ∧ Tramo l (3*n+2) (d+2)) ∨
    (s=6*l+1 ∧ Tramo l (3*n+2) (d+1)) := by
  obtain ⟨v,h,o,y⟩ := p
  rcases q.2.2 with g|g
  · refine Or.inl ⟨g,3*v,?_,by omega,?_⟩
    · rw [Nat.mul_left_comm];omega
    rw [Nat.mul_left_comm]; omega
  rw [Nat.pow_succ',Nat.mul_assoc] at h y
  refine Or.inr ⟨g,3*v,?_,by omega,?_⟩
  · rw [Nat.mul_left_comm]; omega
  rw [Nat.mul_left_comm]; omega

theorem fechas (q : Indice s l) (p : Reloj s n d) :
    (s=3*l ∧ Primero l (3*n+2) (d+4)) ∨
    (s=6*l+1 ∧ Primero l (3*n+2) (d+3)) := by
  rcases elegido q p with ⟨g,v⟩|⟨g,v⟩
  · exact Or.inl ⟨g,primero v⟩
  exact Or.inr ⟨g,primero v⟩

#print axioms primero
#print axioms univoco
#print axioms elegido
#print axioms fechas
end RetornoElegido
