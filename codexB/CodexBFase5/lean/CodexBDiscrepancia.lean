import CodexBPeriodicas

/- Codex B · Discrepancia natural de cualquier predicado de una vuelta,
   uniforme en el predicado y válida en toda progresión fija de orígenes. -/
namespace CodexBDiscrepancia
open Finset CodexBFila CodexBPeriodicas CodexBConteoUniforme
variable {k x y N m r u : ℕ} {P Q R : ℕ → Prop}

def sobre (Q : ℕ → Prop) (r u x : ℕ) := Q (r+u*x)
def Fuera (k x : ℕ) := Admite x ∧ ¬Estable k x
noncomputable def n (P : ℕ → Prop) (r u N : ℕ) := cuenta (sobre (Pregunta P) r u) N
noncomputable def a (P : ℕ → Prop) (r u k : ℕ) := cuenta (sobre (Perfil P k) r u) (M k)

theorem resto (q : Periodica Q m) (h : 0<m) (N : ℕ) :
    Cerca (cuenta Q N*m) (cuenta Q m*N) (m*m) := by
  have t := repite q (N%m) (N/m)
  have eq := Nat.mod_add_div N m
  have j := Nat.mod_lt N h
  have c := menor Q (N%m)
  have g := menor Q m
  rw [eq] at t
  have u := Nat.mul_le_mul_right m (c.trans j.le)
  have v := Nat.mul_le_mul g j.le
  constructor <;> linarith only [u,v,congrArg (· * m) t,
      congrArg (cuenta Q m * ·) eq,Nat.zero_le (cuenta Q m*(N%m)),
      Nat.zero_le (cuenta Q (N%m)*m)]

theorem aproxima (s : ∀ x, P x → Q x ∨ R x) (N : ℕ) :
    cuenta P N ≤ cuenta Q N+cuenta R N := by
  classical
  apply le_trans _ (card_union_le ((range N).filter Q) ((range N).filter R))
  apply card_le_card
  intro x h
  obtain ⟨t,g⟩ := mem_filter.mp h
  rcases s x g with a|a
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨t,a⟩))
  exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨t,a⟩))

theorem periodo (q : Periodica Q m) (r u : ℕ) : Periodica (sobre Q r u) m :=
  fun _ _ e=>q _ _ ((e.mul_left u).add_left r)

theorem cambia (l : 0<k) (p : Respeta P) (N r u : ℕ) :
    Cerca (n P r u N) (cuenta (sobre (Perfil P k) r u) N)
      (cuenta (sobre (Fuera k) r u) N) := by
  constructor
  · apply aproxima
    intro i h
    by_cases e : Fuera k (r+u*i)
    · exact Or.inr e
    exact Or.inl ((coincide l p e).mpr h)
  apply aproxima
  intro i h
  by_cases e : Fuera k (r+u*i)
  · exact Or.inr e
  exact Or.inl ((coincide l p e).mp h)

theorem errores (l : 0<k) (h : 2^(16225*k)≤N) (g : 0<u) (r : ℕ) :
    cuenta (sobre (Fuera k) r u) N*2^k ≤ 29770*(r+u*N) := by
  classical
  let S := (range N).filter (sobre (Fuera k) r u)
  let f (x : ℕ) := r+u*x
  have i : Function.Injective f := fun _ _ e=>Nat.eq_of_mul_eq_mul_left g (Nat.add_left_cancel e)
  have t := h.trans ((Nat.le_mul_of_pos_left N g).trans (Nat.le_add_left _ r))
  change S.card*2^k≤_
  rw [←card_image_of_injective _ i]
  apply CodexBConteoUniforme.global l t
  intro x q
  obtain ⟨z,a,rfl⟩ := mem_image.mp q
  obtain ⟨w,d⟩ := mem_filter.mp a
  exact ⟨Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (mem_range.mp w) g) _,d⟩

theorem uniforme (p : Respeta P) (l : 0<k) (h : 2^(16225*k)≤N)
    (g : 0<u) (r : ℕ) :
    Cerca (n P r u N*M k*2^k) (a P r u k*N*2^k)
      ((29770*(r+u*N)+N)*M k) := by
  obtain ⟨h1,h2⟩ := tamano l
  obtain ⟨t,v⟩ := resto (periodo (perfil P k) r u) h1 N
  obtain ⟨i,j⟩ := cambia l p N r u
  have e := Nat.mul_le_mul_right (M k) (errores l h g r)
  have m := Nat.mul_le_mul_right (M k) (h2.trans h)
  unfold a
  constructor
  · linarith only [e,m,Nat.mul_le_mul_right (2^k) t,Nat.mul_le_mul_right (M k*2^k) i]
  linarith only [e,m,Nat.mul_le_mul_right (2^k) v,Nat.mul_le_mul_right (M k*2^k) j]

end CodexBDiscrepancia
#print axioms CodexBDiscrepancia.resto
#print axioms CodexBDiscrepancia.errores
#print axioms CodexBDiscrepancia.uniforme
