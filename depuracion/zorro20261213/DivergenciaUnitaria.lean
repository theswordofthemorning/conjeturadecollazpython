/- Una cadena infinita de flechas de coste uno implica divergencia
   ordinaria. La condición de separación desde un positivo llega a
   un terminal que mantiene la separación. -/
import CadenaUnitaria
namespace DivergenciaUnitaria
open Salidas TerminalesHuella VecinasPrefijo CadenaUnitaria
variable {s x : Nat}

theorem triple (h : Separada x) : 9*x≤8*iterar 3 x := by
  have a : x%2=0 → T x%4=3 := h 0
  have b : T x%2=0 → T (T x)%4=3 := h 1
  change 9*x≤8*T (T (T x))
  have f (y : Nat) : (y%2=0 ∧ 2*T y=y) ∨ 2*T y=3*y+1 := by
    unfold T
    split <;> omega
  have i : x%2≠0 ∨ T x%4=3 := if e : x%2=0 then Or.inr (a e) else Or.inl e
  have j : T x%2≠0 ∨ T (T x)%4=3 := if e : T x%2=0 then Or.inr (b e) else Or.inl e
  have := f x
  have := f (T x)
  have := f (T (T x))
  omega

theorem diverge (h : Separada x) (g : 0<x) (M j : Nat) (v : 3*M≤j) :
    M<iterar j x := by
  induction M generalizing j with
  | zero => exact positivo g j
  | succ M ih =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤j by omega)
    have a := ih i (by omega)
    have b := triple (cola h i)
    rw [Nat.add_comm 3,sumar]
    omega

theorem terminalDespues (h : Separada x) (b : x%2=1) :
    ∃ i, Continua (iterar i x) := by
  obtain ⟨r,u,q,o⟩ := RachaVisitante.factor (a:=x+1) (by omega)
  have y := Triangulo.racha _ _ _ q
  have m : 3^r%2=1 := by rw [Nat.pow_mod]; simp
  have v : (3^r*u)%2=1 := by rw [Nat.mul_mod,m,o]
  have p : iterar r x%2=0 := by omega
  have f : 3^r*u%3=0 := by
    cases r with
    | zero => omega
    | succ r => rw [Nat.pow_succ',Nat.mul_assoc]; omega
  have j : iterar (r+1) x%3=1 := by
    rw [sumar]
    change T (iterar r x)%3=1
    unfold T
    split <;> omega
  have k : iterar (r+1) x%4=3 := by
    rw [sumar]
    exact h r p
  have z := cola h (r+1)
  exact ⟨r+1,todos z (by omega) (CadenaUnitaria.terminal z k j)⟩

theorem alcanza (h : Separada x) : ∃ i, Continua (iterar i x) := by
  by_cases o : x%2=1
  · exact terminalDespues h o
  have b : T x%4=3 := h 0 (by change x%2=0; omega)
  obtain ⟨i,p⟩ := terminalDespues (cola h 1) (by change T x%2=1; omega)
  exact ⟨1+i,by rw [sumar]; exact p⟩

theorem existencia : (∃ x, 0<x ∧ Separada x) ↔ ∃ s, Continua s := by
  constructor
  · rintro ⟨x,_,h⟩
    obtain ⟨i,q⟩ := alcanza h
    exact ⟨_,q⟩
  rintro ⟨s,g⟩
  obtain ⟨_,b,_⟩ := hereda g
  have := FlechaUnitaria.crece b
  exact ⟨s,by omega,separada g⟩

end DivergenciaUnitaria
#print axioms DivergenciaUnitaria.triple
#print axioms DivergenciaUnitaria.diverge
#print axioms DivergenciaUnitaria.alcanza
#print axioms DivergenciaUnitaria.existencia
