import CodexBRelojDeClase

/- Codex B · Si se encierra un suceso en una sola casilla para
   relojes arbitrariamente grandes, tiene densidad cero en toda
   progresión fija. Se admite una unión finita de tales sucesos. -/
namespace CodexBDensidadCero
open CodexBSaldoRelativo CodexBClaseComun CodexBMediaComun
open CodexBPeriodicas CodexBDiscrepancia Filter Topology Finset
noncomputable section
variable {P Q : ℕ → Prop} {F : ℕ → ℕ → Prop} {z : ℕ} {p : ℝ}

theorem positiva (P : ℕ → Prop) (n : ℕ) : 0≤media P n :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem domina (e : ∀ x, P x → Q x) (r u n : ℕ) :
    media (sobre P r u) n≤media (sobre Q r u) n := by
  classical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x h
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,e _ (mem_filter.mp h).2⟩

theorem encierra (h : ∀ ε : ℝ, 0<ε → ∃ Q p, Comun Q p ∧ p<ε ∧ ∀ x, P x → Q x) :
    Comun P 0 := by
  intro r u l
  apply Metric.tendsto_nhds.mpr
  intro ε a
  obtain ⟨Q,p,s,w,e⟩ := h ε a
  filter_upwards [(s r u l).eventually_lt_const w] with n t
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (positiva _ _)]
  exact (domina e _ _ _).trans_lt t

theorem menor (h : Comun Q 0) (e : ∀ x, P x → Q x) : Comun P 0 :=
  encierra (fun _ a=>⟨_,_,h,a,e⟩)

theorem union (h : Comun P 0) (t : Comun Q 0) : Comun (fun x=>P x ∨ Q x) 0 := by
  intro r u l
  have a := (h r u l).add (t r u l)
  rw [add_zero] at a
  apply squeeze_zero (positiva _) _ a
  intro n
  unfold media
  rw [←add_div,←Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (aproxima (fun _ e=>e) n))
    (Nat.cast_nonneg _)

theorem finitos (b : ℕ) (h : ∀ i, Comun (F i) 0) : Comun (fun x=>∃ i≤b, F i x) 0 := by
  induction b with
  | zero => simpa using h 0
  | succ b ih =>
    apply menor (union ih (h (b+1)))
    rintro x ⟨i,l,e⟩
    rcases lt_or_eq_of_le l with a|rfl
    · exact Or.inl ⟨i,by omega,e⟩
    exact Or.inr e

theorem casillas (v : 0<z) (h : ∀ b, ∃ c m r i,
    b<m ∧ Coherente z c m ∧ ∀ x, P x → Casilla z c m r i x) :
    Comun P 0 := by
  obtain ⟨μ,g,t⟩ := CodexBClaseComun.positiva v
  apply encierra
  intro ε e
  obtain ⟨b,u⟩ := exists_nat_gt (μ/ε)
  obtain ⟨c,m,r,i,l,f,q⟩ := h b
  have j : μ/ε<m := u.trans (by exact_mod_cast l)
  have y : 0<m := by omega
  have k : μ/m<ε := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ e,mul_comm] at j
    exact j
  exact ⟨_,_,CodexBClaseReloj.general f y g r i,k,q⟩

theorem relativa (v : 0<z) (s : Comun P 0) (a b : ℕ) (k : 0<b) :
    Tendsto (CodexBClaseReloj.proporcion P (Clase z) a b) atTop (𝓝 0) := by
  obtain ⟨μ,g,t⟩ := CodexBClaseComun.positiva v
  have q := (s a b k).div (g a b k) t.ne'
  rw [zero_div] at q
  apply q.congr'
  filter_upwards [eventually_ge_atTop 1] with n l
  exact div_div_div_cancel_right₀ (by exact_mod_cast (show n≠0 by omega) : (n:ℝ)≠0) _ _

end
end CodexBDensidadCero
#print axioms CodexBDensidadCero.finitos
#print axioms CodexBDensidadCero.casillas
#print axioms CodexBDensidadCero.relativa
