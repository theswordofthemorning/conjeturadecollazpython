import CodexBLecturaUves

/- Codex B · Comprobación ejecutable de que un origen ya está resuelto
   al nivel k. La ausencia de tal certificado se lee en las dos V. -/
namespace CodexBTestUves
open Salidas CodexBPrimerExceso CodexBMinimoFranja CodexBEntrada
open CodexBLecturaUves CodexBIdentidad IgualdadIdentitaria
variable {x d k N : ℕ}

def verifica (N : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | d+1,x => decide (x<N) && (decide (x=1) || verifica N d (T x))

theorem dos (i : ℕ) : iterar i 1≤2 := by
  have v : iterar i 1=1 ∨ iterar i 1=2 := by
    induction i with
    | zero => exact .inl rfl
    | succ i ih =>
      rw [CodexBVisita.paso]
      rcases ih with h|h <;> rw [h] <;> decide
  omega

theorem valida (u : 2<N) (g : verifica N d x=true) :
    hits 1 x ∧ ∀ i, iterar i x<N := by
  induction d generalizing x with
  | zero => contradiction
  | succ d ih =>
    simp only [verifica,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at g
    rcases g with ⟨_,rfl|r⟩
    · exact ⟨⟨0,rfl⟩,fun i=>(dos i).trans_lt u⟩
    obtain ⟨⟨j,e⟩,q⟩ := ih r
    refine ⟨⟨j+1,e⟩,?_⟩
    rintro (_|i)
    · assumption
    exact q i

theorem inversa (l : ∀ i, iterar i x<N) {i : ℕ} (m : i<d) (e : iterar i x=1) :
    verifica N d x=true := by
  induction d generalizing x i with
  | zero => omega
  | succ d ih =>
    simp only [verifica,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    refine ⟨l 0,?_⟩
    cases i with
    | zero => exact .inl e
    | succ i => exact .inr (ih (x:=T x) (fun k=>l (k+1)) (by omega : i<d) e)

def Pendiente (k x : ℕ) := 0<x ∧ verifica (2^k) (2^k) x=false
instance (k x : ℕ) : Decidable (Pendiente k x) := by unfold Pendiente;infer_instance

theorem exacto (h : 2≤k) :
    Pendiente k x ↔ LlegaAlto k x ∨ (0<x ∧ ¬LlegaA1 x) := by
  have u : 2<2^k := h.trans_lt Nat.lt_two_pow_self
  constructor
  · rintro ⟨p,v⟩
    by_cases a : ∀ i, iterar i x<2^k
    · refine .inr ⟨p,?_⟩
      intro s
      obtain ⟨i,l,e⟩ := corta p a (llega (by exact ⟨1,rfl⟩ : Periodico 1)
        ((llega_a_1_iff _).mp s))
      have := inversa a l e
      simp_all
    push Not at a
    exact .inl ⟨p,a⟩
  intro r
  refine ⟨r.elim And.left And.left,?_⟩
  by_contra! g
  obtain ⟨⟨i,e⟩,w⟩ := valida u (by simpa using g)
  rcases r with ⟨_,j,b⟩|⟨_,b⟩
  · exact (w j).not_ge b
  apply b
  exact (llega_a_1_iff _).mpr ((shortcut _ _).mpr ⟨i,0,e⟩)

theorem uves (h : 2≤k) (p : 0<x) (l : x<2^k) :
    Pendiente k x ↔ Afuera k x ∨ Adentro k x := by
  rw [exacto h,afuera p l]
  constructor
  · rintro (a|⟨_,w⟩)
    · exact .inl a
    by_cases v : ∀ i, iterar i x<2^k
    · exact .inr (ciclo p v w)
    push Not at v
    exact .inl ⟨p,v⟩
  exact fun v=>v.imp_right (fun g=>⟨p,otro g⟩)

end CodexBTestUves

#print axioms CodexBTestUves.valida
#print axioms CodexBTestUves.exacto
#print axioms CodexBTestUves.uves
