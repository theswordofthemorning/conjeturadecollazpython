import CodexBPrecioInverso

/- Codex B · Test finito exacto sobre el árbol inverso de z.
   Con presupuesto w basta profundidad 2w. El primer corte permite
   saltar subárboles enteros. -/
namespace CodexBFiltroInverso
open CodexBPrecioInverso Salidas Reinicios
variable {j m a z w s d x : ℕ}

def revisa (m a : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_=>true
  | s+1,j,w,z=>
    if Corta m a j w z then true else
    decide (m≤z ∧ a≤2^j*3^w) &&
    revisa m a s (j+1) w (2*z) &&
    (w==0 || z%3 != 2 || revisa m a s (j+1) (w-1) ((2*z-1)/3))

def Hasta (s m a j w z : ℕ) := ∀ d<s, ∀ x, iterar d x=z → peso d x≤w →
  m≤x ∧ a≤2^(j+d)*3^(w-peso d x)

theorem suficiente (h : revisa m a s j w z=true) : Hasta s m a j w z := by
  induction s generalizing j w z with
  | zero => intro d e;omega
  | succ s ih =>
    rw [revisa] at h
    split at h
    · rename_i u
      exact fun d _=>corta u d
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
      beq_iff_eq,bne_iff_ne] at h
    rintro (_|n) l x g p
    · change x=z at g
      subst x
      simpa [peso] using h.1.1
    rw [show j+n.succ=j+1+n by omega]
    rcases Nat.mod_two_eq_zero_or_one (iterar n x) with e|e
    · obtain ⟨u,v⟩ := CodexBPrecioInverso.par g e
      rw [v] at p ⊢
      exact ih h.1.2 n (by omega) x u p
    obtain ⟨v,u,b⟩ := CodexBPrecioInverso.impar g e
    rw [b] at p ⊢
    rw [show w-(peso n x+1)=w-1-peso n x by omega]
    exact ih (h.2.resolve_left (by omega)) n (by omega) x u (by omega)

theorem necesaria (h : Domina m a j w z) (s : ℕ) :
    revisa m a s j w z=true := by
  induction s generalizing j w z with
  | zero => rfl
  | succ s ih =>
    rw [revisa]
    split
    · rfl
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
    refine ⟨⟨by simpa [peso] using h 0 z rfl (by simp [peso]),ih ?_⟩,?_⟩
    · intro d x g p
      have v : T (2*z)=z := by rw [T,ite_eq_left (by omega)];omega
      have t := h (d+1) x (by rw [CodexBVisita.paso,g,v])
        (by rw [CodexBImparesDistintos.peso_uno,g];omega)
      rwa [CodexBImparesDistintos.peso_uno,g,show 2*z%2=0 by omega,add_zero,
        show j+(d+1)=j+1+d by omega] at t
    by_cases r : w=0 ∨ z%3≠2
    · exact .inl r
    right
    apply ih
    intro d x g p
    have v : T ((2*z-1)/3)=z := by unfold T;split <;> omega
    have t := h (d+1) x (by rw [CodexBVisita.paso,g,v])
      (by rw [CodexBImparesDistintos.peso_uno,g];omega)
    rwa [CodexBImparesDistintos.peso_uno,g,show ((2*z-1)/3)%2=1 by omega,
      show j+(d+1)=j+1+d by omega,show w-(peso d x+1)=w-1-peso d x by omega] at t

theorem lejos (h : m≤z ∧ a≤3^w) (l : 2*w≤d)
    (g : iterar d x=z) (p : peso d x≤w) :
    m≤x ∧ a≤2^(0+d)*3^(w-peso d x) := by
  have t : z≤x := by
    simpa using CodexBTamanoSocio.amplifica (b:=0)
      (show CodexBTrazo.Trazo d (peso d x) x z from ⟨g,rfl⟩) (by omega)
  refine ⟨h.1.trans t,h.2.trans ?_⟩
  calc
    3^w ≤ 4^w := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*w) := by rw [pow_mul];rfl
    _ ≤ 2^(0+d) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)

theorem exacto (h : m≤z ∧ a≤3^w) :
    revisa m a (2*w) 0 w z=true ↔ Domina m a 0 w z := by
  refine ⟨fun v d x g p=>?_,fun v=>necesaria v _⟩
  rcases lt_or_ge d (2*w) with l|l
  · exact suficiente v d l x g p
  exact lejos h l g p

end CodexBFiltroInverso
#print axioms CodexBFiltroInverso.suficiente
#print axioms CodexBFiltroInverso.necesaria
#print axioms CodexBFiltroInverso.lejos
#print axioms CodexBFiltroInverso.exacto
