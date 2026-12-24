import CodexBAvocetasUnaFranjaSinConstantesOcultas

/- Codex B · R864 · Avocetas. La cancelación por paridad se comprueba borrando dos copias del mismo índice. La lista final de dos extremos certifica que las dos respuestas coinciden. -/
namespace CodexBAvocetasBorrarLasParejasDeIndices
open CodexBAvocetasDiferencias (Fila nula_iff)
variable {a b i j k v z D x w d y : ℕ} {f g : Fila}

def lee (f : Fila) : List ℕ → Bool
  | [] => false
  | i::l => f i ^^ lee f l

def agrega (i : ℕ) (l : List ℕ) := if i∈l then l.erase i else i::l

def reduce : List ℕ → List ℕ
  | [] => []
  | i::l => agrega i (reduce l)

def Pareja (l : List ℕ) (i j : ℕ) := reduce l=[i,j] ∨ reduce l=[j,i]

instance (l : List ℕ) (i j : ℕ) : Decidable (Pareja l i j) := by unfold Pareja;infer_instance

theorem junta (f : Fila) (l r : List ℕ) :
    lee f (l++r)=(lee f l ^^ lee f r) := by
  induction l with
  | nil => simp [lee]
  | cons i l ih => rw [List.cons_append,lee,ih,lee,Bool.xor_assoc]

theorem borra {l : List ℕ} (h : i∈l) (f : Fila) :
    lee f (l.erase i)=(f i ^^ lee f l) := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    by_cases e : j=i
    · subst j
      simp [lee]
    rw [List.erase_cons_tail (by simpa using e),lee,ih (by simpa [Ne.symm e] using h),
      lee,Bool.xor_left_comm]

theorem conserva (f : Fila) (l : List ℕ) : lee f (reduce l)=lee f l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [reduce,agrega,lee,←ih]
    split
    · exact borra (by assumption) _
    rfl

theorem extremos {l : List ℕ} (p : Pareja l i j) (t : lee f l=false) : f i=f j := by
  rw [←conserva] at t
  rcases p with h|h <;> rw [h] at t <;>
    simp only [lee,Bool.xor_false,nula_iff] at t
  · exact t
  exact t.symm

end CodexBAvocetasBorrarLasParejasDeIndices
#print axioms CodexBAvocetasBorrarLasParejasDeIndices.junta
#print axioms CodexBAvocetasBorrarLasParejasDeIndices.borra
#print axioms CodexBAvocetasBorrarLasParejasDeIndices.conserva
#print axioms CodexBAvocetasBorrarLasParejasDeIndices.extremos
