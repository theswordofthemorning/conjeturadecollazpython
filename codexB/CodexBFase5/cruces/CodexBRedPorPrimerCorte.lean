import CodexBCorteDeLaRed

/- Codex B · La reunión en ventanas que acaban al encontrar
   el primer punto prohibido es ya una equivalencia. Admite
   ventanas infinitas si el punto no aparece. -/
namespace CodexBRedPorPrimerCorte
open Salidas (iterar sumar)
open CodexBRelojSinCota (vista)
attribute [local irreducible] Salidas.T iterar
variable {p : ℕ → Prop} {x y z r i j n : ℕ}

def sigue (p : ℕ → Prop) (x i : ℕ) := ∀ k < i, p (iterar k x)
def alcanza (p : ℕ → Prop) (x z : ℕ) := ∃ i, sigue p x i ∧ iterar i x=z
def junto (p : ℕ → Prop) (x y : ℕ) := ∃ z, alcanza p x z ∧ alcanza p y z
def salida (p : ℕ → Prop) (x z : ℕ) := alcanza p x z ∧ ¬p z
def minima (p : ℕ → Prop) (x : ℕ) := ∀ y, 0<y → junto p x y → x≤y

theorem quedan (h : sigue p x i) (a : j ≤ i) : sigue p x j :=
  fun _ b=>h _ (b.trans_le a)

theorem separa (p : ℕ → Prop) (x i j : ℕ) :
    sigue p x (i+j) ↔ sigue p x i ∧ sigue p (iterar i x) j := by
  constructor
  · intro h
    refine ⟨quedan h (by omega),fun k a=>?_⟩
    rw [←sumar]
    exact h _ (by omega)
  rintro ⟨a,b⟩ k l
  rcases lt_or_ge k i with u|u
  · exact a k u
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [sumar]
  exact b m (by omega)

theorem concatena (h : alcanza p x y) (g : alcanza p y z) : alcanza p x z := by
  obtain ⟨i,a,rfl⟩ := h
  obtain ⟨j,b,f⟩ := g
  exact ⟨i+j,(separa _ _ _ _).mpr ⟨a,b⟩,by rwa [sumar]⟩

theorem comienza (p : ℕ → Prop) (x : ℕ) : alcanza p x x :=
  ⟨0,by intro i l;omega,by rw [iterar]⟩

theorem compara (a : alcanza p x y) (b : alcanza p x z) :
    alcanza p y z ∨ alcanza p z y := by
  obtain ⟨i,f,rfl⟩ := a
  obtain ⟨j,g,rfl⟩ := b
  rcases le_total i j with l|l
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
    exact Or.inl ⟨m,((separa _ _ _ _).mp g).2,(sumar _ _ _).symm⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  exact Or.inr ⟨m,((separa _ _ _ _).mp f).2,(sumar _ _ _).symm⟩

theorem invierte (a : junto p x y) : junto p y x := by
  obtain ⟨v,f,g⟩ := a
  exact ⟨v,g,f⟩

theorem transitiva (a : junto p x y) (b : junto p y z) : junto p x z := by
  obtain ⟨u,f,g⟩ := a
  obtain ⟨v,h,k⟩ := b
  rcases compara g h with t|t
  · exact ⟨v,concatena f t,k⟩
  exact ⟨u,f,concatena k t⟩

theorem equivalencia (p : ℕ → Prop) : Equivalence (junto p) :=
  ⟨fun x=>⟨x,comienza _ _,comienza _ _⟩,invierte,transitiva⟩

theorem ultimo (a : ¬p x) (h : alcanza p x y) : y=x := by
  obtain ⟨i,g,rfl⟩ := h
  cases i with
  | zero => rw [iterar]
  | succ i =>
    have t := g 0 (by omega)
    rw [iterar] at t
    contradiction

theorem unica (a : salida p x y) (b : salida p x z) : y=z := by
  rcases compara a.1 b.1 with t|t
  · exact (ultimo a.2 t).symm
  exact ultimo b.2 t

theorem grupo (a : salida p x z) : junto p x y ↔ salida p y z := by
  constructor
  · rintro ⟨v,h,k⟩
    refine ⟨?_,a.2⟩
    rcases compara h a.1 with t|t
    · exact concatena k t
    rwa [←ultimo a.2 t]
  exact fun h=>⟨z,a.1,h.1⟩

theorem minimo (a : salida p x z) :
    minima p x ↔ ∀ y, 0<y → salida p y z → x≤y := by
  simp only [minima,grupo a]

theorem menor (a : sigue p x i) (l : ¬p (iterar i x)) (g : ¬minima p x) :
    vista x i := by
  have f : salida p x (iterar i x) := ⟨⟨i,a,rfl⟩,l⟩
  rw [minimo f] at g
  push Not at g
  obtain ⟨y,b,h,d⟩ := g
  obtain ⟨j,_,e⟩ := h.1
  exact ⟨y,b,d,j,e⟩

theorem primero (h : ¬sigue p x n) : ∃ i<n, sigue p x i ∧ ¬p (iterar i x) := by
  classical
  unfold sigue at h
  push Not at h
  let i := Nat.find h
  obtain ⟨f,g⟩ := Nat.find_spec h
  exact ⟨i,f,fun j l=>of_not_not (fun a=>Nat.find_min h l ⟨l.trans f,a⟩),g⟩

theorem conserva (g : ¬vista x n) (h : ¬sigue p x n) : minima p x := by
  obtain ⟨i,l,a,f⟩ := primero h
  by_contra b
  exact g (CodexBRelojSinCota.sufijo (menor a f b) l.le)

end CodexBRedPorPrimerCorte
#print axioms CodexBRedPorPrimerCorte.equivalencia
#print axioms CodexBRedPorPrimerCorte.unica
#print axioms CodexBRedPorPrimerCorte.grupo
#print axioms CodexBRedPorPrimerCorte.menor
#print axioms CodexBRedPorPrimerCorte.conserva
