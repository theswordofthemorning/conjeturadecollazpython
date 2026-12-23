import CodexBCancelarTotal

/- Codex B · Dos pruebas de listas se comparan con el mismo corte.
   La primera solo prohíbe empates al mismo reloj. La segunda prohíbe
   usar las dos entradas de una V aun en fechas distintas. -/
namespace CodexBReglaV
open Salidas Finset CodexBCancelarV
variable {s t : Finset ℕ} {i j k d n m x y : ℕ} {R : ℕ → Finset ℕ → Prop}

def Reloj (d : ℕ) (s : Finset ℕ) :=
  ∀ x∈s, ∀ y∈s, iterar d x=iterar d y → x=y

structure Regla (R : ℕ → Finset ℕ → Prop) : Prop where
  vacia : ∀ d, R d ∅
  menos : ∀ ⦃s t d i⦄, R d s → t⊆s → i≤d → R i t
  unica : ∀ ⦃s d⦄, R d s → Reloj d s

theorem atras (h : Reloj d s) (l : i≤d) : Reloj i s := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  intro x a y b g
  exact h x a y b (by rw [sumar,sumar,g])

theorem debil : Regla Reloj := by
  refine ⟨fun _ _ h=>by simp at h,?_,fun _ _ p=>p⟩
  exact fun _ _ _ _ a b c x u y v=>atras a c _ (b u) _ (b v)

theorem fuerte : Regla Cancela := by
  refine ⟨fun _ _ h=>by simp at h,fun _ _ _ _ h q v=>reduce h q v,?_⟩
  exact fun _ _ h _ p _ q=>mismo h le_rfl p q

def Cabe (n : ℕ) (s : Finset ℕ) := ∀ x∈s, 0<x ∧ x<32^n
def Apta (R : ℕ → Finset ℕ → Prop) (n : ℕ) (s : Finset ℕ) :=
  Cabe n s ∧ R (5*n) s

def Fija (R : ℕ → Finset ℕ → Prop) (s : Finset ℕ) :=
  (∀ x∈s, 0<x) ∧ ∀ d, R d s

def corta (n : ℕ) (s : Finset ℕ) := s.filter (fun x=>x<32^n)

theorem corta_apta (r : Regla R) (p : Apta R m s) (l : n≤m) : Apta R n (corta n s) := by
  exact ⟨fun x t=>⟨(p.1 x (mem_filter.mp t).1).1,(mem_filter.mp t).2⟩,
    r.menos p.2 (filter_subset _ _) (Nat.mul_le_mul_left _ l)⟩

theorem pronto (p : Fija R s) : ∃ n, ∀ m≥n, Apta R m s := by
  refine ⟨∑ x∈s, x,?_⟩
  intro m l
  refine ⟨?_,p.2 _⟩
  intro x h
  have y := single_le_sum (f:=fun z : ℕ=>z) (fun _ _=>Nat.zero_le _) h
  exact ⟨p.1 x h,lt_of_le_of_lt (y.trans l) (Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (by decide) _))⟩

theorem finita (n : ℕ) : {s | Cabe n s}.Finite := by
  apply (powerset (Ico 1 (32^n))).finite_toSet.subset
  exact fun s h=>mem_powerset.mpr (fun _ p=>mem_Ico.mpr (h _ p))

theorem resuelve (r : Regla R) (n : ℕ) : ∃ N, ∀ m≥N, ∀ s,
    Cabe n s → R (5*m) s → Fija R s := by
  classical
  have f : ∀ s, ∃ d, Cabe n s → R (5*d) s → Fija R s := by
    intro s
    by_cases t : ∀ i, R i s
    · exact ⟨0,fun p _=>⟨fun _ h=>(p _ h).1,t⟩⟩
    push Not at t
    obtain ⟨i,v⟩ := t
    exact ⟨i,fun _ p=>absurd (r.menos p (by exact Subset.rfl) (by omega : i≤5*i)) v⟩
  choose d g using f
  let u := (finita n).toFinset
  refine ⟨u.sup d,?_⟩
  intro m l s a p
  have k : d s≤m := (le_sup (s:=u) (f:=d) (show s∈u by simp [u,a])).trans l
  exact g _ a (r.menos p Subset.rfl (Nat.mul_le_mul_left _ k))

end CodexBReglaV

#print axioms CodexBReglaV.debil
#print axioms CodexBReglaV.fuerte
#print axioms CodexBReglaV.resuelve

