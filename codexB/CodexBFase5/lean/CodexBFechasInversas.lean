import CodexBInversasRectas

/- Codex B · Aristas inversas bajo un techo. La fecha en el par
   permite descomponer el árbol aun en presencia de ciclos interiores. -/
namespace CodexBFechasInversas
open Salidas CodexBPrimerExceso
variable {x z y b m n i : ℕ}
def rutas (b y : ℕ) : Set (ℕ × ℕ) :=
  {q | iterar q.1 q.2=y ∧ ∀ k<q.1, iterar k q.2≤b}

def inc (q : ℕ × ℕ) := (q.1+1,q.2)

theorem fiel : Function.Injective inc := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  simpa [inc] using e

theorem total (p : b<y) :
    (rutas b y).ncard={x | Sale b x y}.ncard := by
  apply Set.ncard_congr (fun q _ => q.2)
  · rintro ⟨i,x⟩ ⟨a,c⟩
    change Sale b x y
    exact desde c (by rw [a];exact .fuera p)
  · rintro ⟨i,x⟩ ⟨j,z⟩ ⟨a,c⟩ ⟨u,v⟩ (e : x=z)
    subst z
    rcases lt_trichotomy i j with g|g|g
    · exact ((v i g).not_gt (a.symm ▸ p)).elim
    · rw [g]
    · exact ((c j g).not_gt (u.symm ▸ p)).elim
  · intro z g
    obtain ⟨j,r,h⟩ := hasta g
    exact ⟨(j,z),⟨r,h⟩,rfl⟩

def trozo (b z : ℕ) : Set (ℕ × ℕ) := if z≤b then rutas b z else ∅
def derecho (b y : ℕ) : Set (ℕ × ℕ) :=
  if y%3=2 then trozo b ((2*y-1)/3) else ∅

theorem en {q : ℕ × ℕ} : q ∈ trozo b z ↔ z≤b ∧ q ∈ rutas b z := by
  unfold trozo
  split <;> simp_all

theorem rama {q : ℕ × ℕ} :
    q ∈ derecho b y ↔ y%3=2 ∧ (2*y-1)/3≤b ∧ q ∈ rutas b ((2*y-1)/3) := by
  unfold derecho
  split <;> simp_all [en]

theorem plano (b y : ℕ) :
    rutas b y = insert (0,y) (inc '' (trozo b (2*y) ∪ derecho b y)) := by
  ext ⟨i,x⟩
  constructor
  · rintro ⟨(a : iterar i x=y),(c : ∀ k< i, iterar k x≤b)⟩
    cases i with
    | zero => exact .inl (by change x=y at a;rw [a])
    | succ i =>
      rw [CodexBVisita.paso] at a
      have u := c i (by omega)
      have l : ∀ k< i,iterar k x≤b := fun k h=>c k (by omega)
      refine .inr ⟨(i,x),?_,rfl⟩
      rw [Set.mem_union,en,rama]
      unfold T at a
      split at a
      · exact .inl ⟨by omega,by change iterar i x=2*y;omega,l⟩
      · exact .inr ⟨by omega,by omega,by change iterar i x=(2*y-1)/3;omega,l⟩
  · intro h
    rcases h with e|⟨⟨j,z⟩,g,f⟩
    · rw [e]
      exact ⟨rfl,by simp⟩
    rw [←f]
    change iterar (j+1) z=y ∧ ∀ k<j+1, iterar k z≤b
    rw [CodexBVisita.paso]
    rw [Set.mem_union,en,rama] at g
    rcases g with ⟨l,(a : iterar j z=2*y),c⟩|⟨p,l,(a : iterar j z=(2*y-1)/3),c⟩
    all_goals
      constructor
      · rw [a];unfold T;split <;> omega
      · intro k g
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ g) with e|e
        · rw [e,a];exact l
        exact c k e

theorem distintos (b y : ℕ) : Disjoint (trozo b (2*y)) (derecho b y) := by
  rw [Set.disjoint_left]
  intro q f g
  obtain ⟨_,e,_⟩ := en.mp f
  obtain ⟨a,_,v,_⟩ := rama.mp g
  omega

def son {α : Type} (s : Set α) (n : ℕ) := s.Finite ∧ s.ncard=n

theorem vacio {α : Type} : son (∅ : Set α) 0 := ⟨Set.finite_empty,Set.ncard_empty _⟩

theorem suma (h : son (trozo b (2*y)) m) (k : son (derecho b y) n) :
    son (rutas b y) (m+n+1) := by
  let s := trozo b (2*y) ∪ derecho b y
  have hs := h.1.union k.1
  have z : (0,y) ∉ inc '' s := by
    rintro ⟨⟨i,x⟩,_,e⟩
    simp [inc] at e
  rw [plano]
  refine ⟨(hs.image inc).insert _,?_⟩
  rw [Set.ncard_insert_of_notMem z (hs.image inc),Set.ncard_image_of_injective _ fiel]
  apply congrArg (·+1)
  exact (Set.ncard_union_eq (distintos b y) h.1 k.1).trans (by rw [h.2,k.2])

end CodexBFechasInversas

#print axioms CodexBFechasInversas.total
#print axioms CodexBFechasInversas.suma
