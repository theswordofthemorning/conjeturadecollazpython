import CodexBDosVecinos

/- Codex B · Permitir una fecha más cambia el grafo. Para certificar
   que no hay vecino menor, basta comparar la última posición de cada
   camino con todas las del otro. -/
namespace CodexBRedDePlazo
open Salidas (T iterar sumar)
open CodexBEncuentroDieciseis
attribute [local irreducible] T iterar QuinceMenos.pendientes
variable {D x y z i j : ℕ}

def toca (D x y : ℕ) := viajero x ∧ viajero y ∧
  ∃ i≤D, ∃ j≤D, iterar i x = iterar j y
def grupo (D : ℕ) := Relation.EqvGen (toca D)
def localMin (D x : ℕ) := ∀ y, y<x → ¬toca D x y
def minimo (D x : ℕ) := ∀ y, grupo D x y → x≤y

theorem dieciseis : minimo 16 x ↔ localMin 16 x := by
  change minima x ↔ _
  rw [CodexBMinimoPorDescenso.criterio CodexBDosVecinos.enlazados]
  exact ⟨fun p y l a=>p y ⟨l,a⟩,fun p y a=>p y a.1 a.2⟩

theorem extremos (a : toca D x y) :
    (∃ i≤D, iterar i x = iterar D y) ∨ (∃ j≤D, iterar j y = iterar D x) := by
  obtain ⟨_,_,i,u,j,v,e⟩ := a
  rcases le_total i j with t|t
  · exact Or.inl ⟨i+(D-j),by omega,by simpa only [Nat.add_sub_of_le v] using continua e (D-j)⟩
  exact Or.inr ⟨j+(D-i),by omega,by simpa only [Nat.add_sub_of_le u] using continua e.symm (D-i)⟩

def evita : ℕ → ℕ → ℕ → Bool
  | 0,x,z => x != z
  | d+1,x,z => x != z && evita d (T x) z

theorem sin (e : evita D x z=true) (u : i≤D) : iterar i x≠z := by
  induction D generalizing x i with
  | zero =>
    rw [show i=0 by omega,iterar]
    simpa only [evita,bne_iff_ne] using e
  | succ d ih =>
    rw [evita,Bool.and_eq_true,bne_iff_ne] at e
    cases i with
    | zero => rw [iterar];exact e.1
    | succ i => rw [iterar];exact ih e.2 (by omega)

def compara (D x y : ℕ) :=
  decide (x≤y) || (evita D y (iterar D x) && evita D x (iterar D y))

theorem control (h : x≤589824)
    (q : QuinceMenos.pendientes.all (compara D x)=true) : localMin D x := by
  intro y l a
  have p := a.2.1
  unfold viajero at p
  rw [Nat.mod_eq_of_lt (l.trans_le h)] at p
  have g := List.all_eq_true.mp q y p
  rw [compara,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at g
  have f := g.resolve_left l.not_ge
  rcases extremos a with ⟨i,t,e⟩|⟨i,t,e⟩
  · exact sin f.2 t e
  exact sin f.1 t e

end CodexBRedDePlazo
#print axioms CodexBRedDePlazo.dieciseis
#print axioms CodexBRedDePlazo.extremos
#print axioms CodexBRedDePlazo.control
