/- Las etiquetas son posiciones de una lista de lados nuevos.
   Se conservan en orden. A lo sumo una posición figura en ambos brazos. -/
namespace GiroFlechas
abbrev Enlace := Nat → Nat → Nat → Prop

def Unico (F : Enlace) :=
  ∀ {i j x y z}, F i x y → F j x z → y=z

def reves (F : Enlace) : Enlace := fun i x y => F i y x
def libre (F : Enlace) : Enlace := fun i x y => F i x y ∨ F i y x

inductive Cadena (F : Enlace) : Nat → Nat → Nat → Nat → Prop where
  | fin {i j x : Nat} : i≤j → Cadena F i j x x
  | paso {i j k x y z : Nat} : i≤k → F k x y → Cadena F k j y z → Cadena F i j x z

variable {F G : Enlace} {i j k l x y z : Nat}

theorem incluir (p : Cadena F i j x y) (f : ∀ a b c, F a b c → G a b c) :
    Cadena G i j x y := by
  induction p with
  | fin h => exact .fin h
  | paso u a _ ih => exact .paso u (f _ _ _ a) ih

theorem abrir (p : Cadena F i j x y) (b : k≤i) : Cadena F k j x y := by
  cases p with
  | fin h => exact .fin (Nat.le_trans b h)
  | paso u a s => exact .paso (Nat.le_trans b u) a s

theorem unir (p : Cadena F i j x y) (q : Cadena F j l y z) : Cadena F i l x z := by
  induction p with
  | fin h => exact abrir q h
  | paso u a _ ih => exact .paso u a (ih q)

theorem normal (h : Unico F) (p : Cadena (libre F) i j x y) :
    ∃ m t, Cadena F i m x t ∧ Cadena (reves F) m j t y := by
  induction p with
  | fin b => exact ⟨_,_,.fin (Nat.le_refl _),.fin b⟩
  | @paso a b c r s t u f _ ih =>
    obtain ⟨m,z,q,w⟩ := ih
    rcases f with f|f
    · exact ⟨m,z,.paso u f q,w⟩
    cases q with
    | fin g => exact ⟨a,r,.fin (Nat.le_refl _),.paso u f (abrir w g)⟩
    | paso g d e =>
      -- r ← s → r. Se eliminan las dos flechas, aun si sus etiquetas difieren.
      rw [h f d]
      exact ⟨m,z,abrir e (Nat.le_trans u g),w⟩

theorem exacta (h : Unico F) :
    Cadena (libre F) i j x y ↔ ∃ m t, Cadena F i m x t ∧ Cadena (reves F) m j t y := by
  refine ⟨normal h,?_⟩
  rintro ⟨_,_,p,q⟩
  exact unir (incluir p (fun _ _ _ g => Or.inl g)) (incluir q (fun _ _ _ g => Or.inr g))

end GiroFlechas
#print axioms GiroFlechas.abrir
#print axioms GiroFlechas.unir
#print axioms GiroFlechas.normal
#print axioms GiroFlechas.exacta
