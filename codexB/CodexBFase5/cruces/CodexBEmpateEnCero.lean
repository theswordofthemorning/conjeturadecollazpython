import CodexBFormulaUniversal
import CodexBEntrada

/- Codex B · Dos fórmulas con el mismo primer valor sólo si z
   es periódico. En el ciclo hay empates de primer valor mínimo
   para todo presupuesto w suficientemente grande. -/
namespace CodexBEmpateEnCero
open Salidas Reinicios CodexBEntrada CodexBMenorPaso
attribute [local irreducible] T iterar peso
variable {x y z d e H w A B : ℕ}

def Empata (z w : ℕ) := ∃ y A B, Ruta z w y A ∧ Ruta z w y B ∧ A≠B ∧
    ∀ u C, Ruta z w u C → y≤u

theorem doble (h : d<e) (f : iterar d y=z) (g : iterar e y=z) : Periodico z := by
  obtain ⟨k,t⟩ := Nat.exists_eq_add_of_lt h
  rw [t,add_assoc,sumar,f] at g
  exact ⟨k,g⟩

theorem retorna (a : Ruta z w y A) (b : Ruta z w y B) (v : A≠B) : Periodico z := by
  obtain ⟨d,f,_,rfl⟩ := a
  obtain ⟨e,g,_,rfl⟩ := b
  rcases lt_trichotomy d e with h|rfl|h
  · exact doble h f g
  · exact (v rfl).elim
  exact doble h g f

theorem diferentes (d k u v : ℕ) :
    2^d*3^u≠2^(d+(k+1))*3^v := by
  intro h
  rw [pow_add,mul_assoc] at h
  have e := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^d) h
  have a := Nat.odd_iff.mp ((by decide +kernel : Odd (3:ℕ)).pow (n:=u))
  rw [pow_succ',mul_assoc] at e
  omega

theorem genera (f : iterar d y=z) (g : iterar (H+1) z=z)
    (l : peso (d+(H+1)) y≤w) (h : ∀ u C, Ruta z w u C → y≤u) :
    Empata z w := by
  have b := l
  rw [Cota.sumaPeso] at b
  refine ⟨y,_,_,⟨d,f,by omega,rfl⟩,⟨d+(H+1),?_,l,rfl⟩,diferentes _ _ _ _,h⟩
  rw [sumar,f,g]

theorem todas (g : Periodico z) : ∃ N, ∀ w≥N, Empata z w := by
  classical
  have b : ∃ y, ∃ d, iterar d y=z := ⟨z,0,by rw [iterar]⟩
  obtain ⟨H,s⟩ := g
  obtain ⟨d,f⟩ := Nat.find_spec b
  refine ⟨peso (d+(H+1)) (Nat.find b),?_⟩
  intro w l
  apply genera f s l
  rintro u C ⟨e,a,_,_⟩
  exact Nat.find_min' b ⟨e,a⟩

theorem criterio (z : ℕ) : Periodico z ↔ ∃ w, Empata z w := by
  constructor
  · intro g
    obtain ⟨N,t⟩ := todas g
    exact ⟨N,t N le_rfl⟩
  rintro ⟨_,_,_,_,a,b,v,_⟩
  exact retorna a b v

theorem uno (l : 0<w) : Empata 1 w := by
  apply genera (y:=1) (d:=0) (H:=1) (by decide +kernel) (by decide +kernel)
    (by rw [show peso (0+(1+1)) 1=1 by decide +kernel];exact l)
  rintro u C ⟨e,a,_,_⟩
  by_contra! h
  have t : ∀ n, iterar n 0=0 := by
    intro n
    induction n with
    | zero => rw [iterar]
    | succ n ih => rw [iterar,show T 0=0 by decide +kernel,ih]
  rw [show u=0 by omega,t] at a
  omega

end CodexBEmpateEnCero
#print axioms CodexBEmpateEnCero.retorna
#print axioms CodexBEmpateEnCero.genera
#print axioms CodexBEmpateEnCero.todas
#print axioms CodexBEmpateEnCero.criterio
#print axioms CodexBEmpateEnCero.uno

