import PerdicesColisiones

/-! El atajo T de Ocelotas se prolonga tras llegar al 1.
    La comparación tiene como primer criterio el precio mayor.
    En caso de empate se elige el menor origen físico. -/
namespace Permanencia

open Ocelotas CasaPlano CasaRetrato PerdicesTamano PerdicesColisiones

def Clase (u v : ℕ) : Prop := ∃ i j, T^[i] u = T^[j] v

def Prioridad (u v i j : ℕ) : Prop :=
  inverso u i < inverso v j ∨ (inverso u i = inverso v j ∧ u < v)

def Mejora (u v : ℕ) : Prop :=
  ∃ i j, T^[i] u = T^[j] v ∧ Prioridad u v i j

def Permanente (n : ℕ) : Prop :=
  0 < n ∧ ∀ m, 0 < m → ¬ Mejora m n

def SinRepetir (n : ℕ) : Prop := Function.Injective (fun k => T^[k] n)

variable {u v r i j : ℕ}

theorem Clase.refl (n : ℕ) : Clase n n := ⟨0,0,rfl⟩

theorem Clase.symm (h : Clase u v) : Clase v u := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨j,i,e.symm⟩

theorem avanzar (h : T^[i] u = T^[j] v) (k : ℕ) :
    T^[i+k] u = T^[j+k] v := by
  rw [add_comm i k, add_comm j k, Function.iterate_add_apply,
      Function.iterate_add_apply, h]

theorem Clase.trans (h : Clase u v) (g : Clase v r) : Clase u r := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨c,d,f⟩ := g
  refine ⟨a+c,d+b,(avanzar e c).trans ?_⟩
  rw [add_comm b c]
  exact avanzar f b

theorem Clase.sin_repetir (h : Clase u v) (f : SinRepetir u) : SinRepetir v := by
  obtain ⟨a,b,e⟩ := h
  intro i j eq
  change T^[i] v = T^[j] v at eq
  have hi := avanzar e i
  have hj := avanzar e j
  have hv : T^[b+i] v = T^[b+j] v := by
    rw [Function.iterate_add_apply, Function.iterate_add_apply,eq]
  exact Nat.add_left_cancel (f (hi.trans (hv.trans hj.symm)))

theorem producto (u i k : ℕ) : inverso u (i+k) =
    inverso u i * inverso (T^[i] u) k := by
  simp only [inverso, S_add, pow_add, div_mul_div_comm]

theorem acompana (e : T^[i] u = T^[j] v) (h : Prioridad u v i j) (k : ℕ) :
    Prioridad u v (i+k) (j+k) := by
  unfold Prioridad at *
  rw [producto, producto, e]
  rcases h with h|⟨h,hu⟩
  · exact Or.inl (mul_lt_mul_of_pos_right h (inverso_pos _ _))
  · exact Or.inr ⟨by rw [h],hu⟩

theorem Mejora.clase (h : Mejora u v) : Clase u v := by
  obtain ⟨a,b,e,_⟩ := h
  exact ⟨a,b,e⟩

theorem Mejora.trans (h : Mejora u v) (g : Mejora v r) : Mejora u r := by
  obtain ⟨a,b,e,h₁⟩ := h
  obtain ⟨c,d,f,h₂⟩ := g
  have h₃ := acompana e h₁ c
  have h₄ := acompana f h₂ b
  rw [add_comm c b] at h₄
  refine ⟨a+c,d+b,(avanzar e c).trans ?_,?_⟩
  · rw [add_comm b c]
    exact avanzar f b
  · rcases h₃ with x|⟨x,x'⟩ <;> rcases h₄ with y|⟨y,y'⟩
    · exact Or.inl (x.trans y)
    · exact Or.inl (lt_of_lt_of_eq x y)
    · exact Or.inl (lt_of_eq_of_lt x y)
    · exact Or.inr ⟨x.trans y, x'.trans y'⟩

theorem irreflexiva (hn : SinRepetir u) : ¬ Mejora u u := by
  rintro ⟨a,b,e,h⟩
  have : a=b := hn e
  subst b
  rcases h with h|h
  · exact (lt_irrefl _ h)
  · exact (lt_irrefl _ h.2)

theorem cota (hv : 0 < v) (hi : SinRepetir v) (h : Mejora u v) :
    (u : ℝ) ≤ v * Real.exp (2 ^ 100) := by
  obtain ⟨a,b,e,p⟩ := h
  have h₁ : inverso u a ≤ inverso v b := p.elim le_of_lt (fun q => le_of_eq q.1)
  calc
    (u : ℝ) = normalizado u 0 := by simp [normalizado, inverso, S]
    _ ≤ normalizado u a := normalizado_monotono u (Nat.zero_le _)
    _ ≤ normalizado v b := by
      simp only [normalizado,e]
      exact mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ v * Real.exp (2 ^ 100) := normalizado_acotado hv hi b

private theorem minimo (s : Finset ℕ) (ne : s.Nonempty)
    (ir : ∀ x ∈ s, ¬Mejora x x) : ∃ x ∈ s, ∀ y ∈ s, ¬Mejora y x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ne
  | @insert a s ha ih =>
    by_cases h : s.Nonempty
    · obtain ⟨b,hb,eb⟩ := ih h (fun x hx => ir x (Finset.mem_insert_of_mem hx))
      by_cases e : Mejora a b
      · refine ⟨a,Finset.mem_insert_self _ _,?_⟩
        intro y hy hy'
        rcases Finset.mem_insert.mp hy with rfl|hs
        · exact ir y hy hy'
        · exact eb y hs (hy'.trans e)
      · refine ⟨b,Finset.mem_insert_of_mem hb,?_⟩
        intro y hy hy'
        rcases Finset.mem_insert.mp hy with rfl|hs
        · exact e hy'
        · exact eb y hs hy'
    · rw [Finset.not_nonempty_iff_eq_empty.mp h] at ir ⊢
      exact ⟨a,by simp,by simpa using ir a (by simp)⟩

theorem existe (hv : 0 < v) (hi : SinRepetir v) :
    ∃ u, Clase u v ∧ Permanente u := by
  classical
  obtain ⟨K,hK⟩ := exists_nat_gt ((v : ℝ) * Real.exp (2 ^ 100))
  let s := insert v ((Finset.range K).filter fun x => 0 < x ∧ Mejora x v)
  have mem : ∀ x, x ∈ s ↔ x=v ∨ 0<x ∧ Mejora x v := by
    intro x
    simp only [s,Finset.mem_insert,Finset.mem_filter,Finset.mem_range]
    constructor
    · exact fun h => h.imp_right And.right
    · intro h
      refine h.imp_right (fun e => ⟨?_,e⟩)
      exact_mod_cast lt_of_le_of_lt (cota hv hi e.2) hK
  have buenos : ∀ x ∈ s, 0<x ∧ Clase x v := by
    intro x hx
    rcases (mem x).mp hx with rfl|h
    · exact ⟨hv,Clase.refl _⟩
    · exact ⟨h.1,h.2.clase⟩
  obtain ⟨a,ha,fa⟩ := minimo s ⟨v,(mem v).mpr (Or.inl rfl)⟩
    (fun x hx => irreflexiva ((buenos x hx).2.symm.sin_repetir hi))
  refine ⟨a,(buenos a ha).2,(buenos a ha).1,?_⟩
  intro b hb e
  apply fa b _ e
  apply (mem b).mpr
  right
  refine ⟨hb,?_⟩
  rcases (mem a).mp ha with rfl|h
  · exact e
  · exact e.trans h.2

theorem orden (h : Permanente u) (hv : 0 < v) (e : T^[i] u = T^[j] v) :
    inverso u i ≤ inverso v j :=
  le_of_not_gt (fun p => h.2 v hv ⟨j,i,e.symm,Or.inl p⟩)

theorem unica (hu : Permanente u) (hv : Permanente v) (e : Clase u v) : u=v := by
  obtain ⟨a,b,h⟩ := e
  have eq := le_antisymm (orden hu hv.1 h) (orden hv hu.1 h.symm)
  rcases lt_trichotomy u v with p|p|p
  · exact False.elim (hv.2 u hu.1 ⟨a,b,h,Or.inr ⟨eq,p⟩⟩)
  · exact p
  · exact False.elim (hu.2 v hv.1 ⟨b,a,h.symm,Or.inr ⟨eq.symm,p⟩⟩)

theorem fuga (h : Permanente u) : FugaPura u := by
  rintro ⟨k,hk⟩
  have h₀ : T^[k] u = T^[0] (T^[k] u) := rfl
  have h₁ := orden h (iter_pos h.1 k) h₀
  have h₂ : (2 : ℝ)^k ≤ 3^S k u := by
    have g : inverso u k ≤ 1 := by simpa [inverso,S] using h₁
    exact (div_le_one (by positivity)).mp g
  have : (2 : ℕ)^k ≤ 3^S k u := by exact_mod_cast h₂
  omega

theorem caracterizacion (hv : 0 < v) :
    SinRepetir v ↔ ∃! u, Clase u v ∧ Permanente u := by
  constructor
  · intro hi
    obtain ⟨a,e,h⟩ := existe hv hi
    exact ⟨a,⟨e,h⟩,fun b hb => unica hb.2 h (hb.1.trans e.symm)⟩
  · rintro ⟨a,⟨e,h⟩,_⟩
    exact e.sin_repetir (rasgo_inyectiva (fuga h))

#print axioms cota
#print axioms existe
#print axioms unica
#print axioms fuga
#print axioms caracterizacion

end Permanencia
