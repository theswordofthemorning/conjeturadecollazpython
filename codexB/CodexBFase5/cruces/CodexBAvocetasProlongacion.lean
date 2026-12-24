import CodexBAvocetasDiferencias

/- Codex B · R630 · Avocetas. Al cubrir la suma de las dos longitudes, una palabra con dos leyes de diferencias admite una prolongación común única. -/
namespace CodexBAvocetasProlongacion
open CodexBAvocetasDiferencias

def Ley (l : List ℕ) (f : Fila) := ∀ i, cadena l f i = false

def integra (s : ℕ) (v : 0<s) (f h : Fila) (i : ℕ) : Bool :=
  if i < s then f i else h (i-s) ^^ integra s v f h (i-s)
termination_by i
decreasing_by omega

variable {l r : List ℕ} {s N : ℕ} {f g h : Fila}

theorem deriva (v : 0<s) (f h : Fila) : dif s (integra s v f h) = h := by
  funext i
  unfold dif
  rw [integra, ite_eq_right (by omega : ¬i+s<s),Nat.add_sub_cancel, Bool.xor_assoc, Bool.xor_self,
    Bool.xor_false]

theorem respeta (v : 0<s) (t : ∀ i<N-s, h i = dif s f i) (i : ℕ) (a : i<N) :
    integra s v f h i = f i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [integra]
    split
    · rfl
    next g =>
      rw [ih (i-s) (by omega) (by omega),t _ (by omega)]
      unfold dif
      rw [Nat.sub_add_cancel (by omega : s ≤ i),Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem prolonga (v : Positiva l) (t : Nula l f N) :
    ∃ g, Ley l g ∧ ∀ i<N, g i=f i := by
  induction l generalizing f N with
  | nil => exact ⟨fun _=>false,fun _=>rfl, fun i a=>(t i (by simpa)).symm⟩
  | cons s l ih =>
    have q := v s (by simp)
    have u : Nula l (dif s f) (N-s) := by
      intro i a
      exact t i (by rw [List.sum_cons];omega)
    obtain ⟨h,b,c⟩ := ih (fun k z=>v k (by simp [z])) u
    refine ⟨integra s q f h,?_,respeta q c⟩
    intro i
    rw [cadena,deriva]
    exact b i

theorem unica (v : Positiva l) (t : Ley l f) (p : Ley l g)
    (h : ∀ i<l.sum, f i=g i) : f=g := by
  induction l generalizing f g with
  | nil => funext i;exact (t i).trans (p i).symm
  | cons s l ih =>
    have q := v s (by simp)
    rw [List.sum_cons] at h
    have e : dif s f=dif s g := by
      apply ih (fun k z=>v k (by simp [z])) t p
      intro i a
      unfold dif
      rw [h (i+s) (by omega),h i (by omega)]
    funext i
    induction i using Nat.strong_induction_on with
    | h i r =>
      by_cases a : i<s
      · exact h i (by omega)
      have j := congrFun e (i-s)
      unfold dif at j
      rw [Nat.sub_add_cancel (by omega : s ≤ i),r (i-s) (by omega),Bool.xor_left_inj] at j
      exact j

theorem cero (l : List ℕ) : cadena l (fun _=>false) = fun _=>false := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [cadena]; exact ih

theorem comun (v : Positiva l) (u : Nula l f N) (w : Nula r f N)
    (b : l.sum+r.sum ≤ N) :
    ∃ g, Ley l g ∧ Ley r g ∧ ∀ i<N, g i=f i := by
  obtain ⟨g,t,o⟩ := prolonga v u
  refine ⟨g,t,?_,o⟩
  have a : cadena l g = fun _=>false := funext t
  have e : cadena r g = fun _=>false := by
    refine unica v ?_ ?_ (fun i h=>?_)
    · intro i
      rw [permutan,a,cero]
    · intro i
      rw [cero]
    · exact (coincide o (by omega)).trans (w i (by omega))
  exact fun i=>congrFun e i

end CodexBAvocetasProlongacion
#print axioms CodexBAvocetasProlongacion.deriva
#print axioms CodexBAvocetasProlongacion.respeta
#print axioms CodexBAvocetasProlongacion.prolonga
#print axioms CodexBAvocetasProlongacion.unica
#print axioms CodexBAvocetasProlongacion.cero
#print axioms CodexBAvocetasProlongacion.comun
