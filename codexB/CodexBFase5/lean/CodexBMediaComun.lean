import CodexBLeyVuelta

/- Codex B · Extender a todos los cortes una densidad calculada
   en los múltiplos de un módulo fijo. -/
namespace CodexBMediaComun
open Finset Filter Topology CodexBPeriodicas CodexBDiscrepancia
variable {P Q : ℕ → Prop} {d N m k : ℕ} {μ : ℝ}

noncomputable def media (Q : ℕ → Prop) (N : ℕ) : ℝ := cuenta Q N / (N : ℝ)
def Comun (Q : ℕ → Prop) (μ : ℝ) :=
  ∀ r u, 0<u → Tendsto (media (sobre Q r u)) atTop (𝓝 μ)

theorem orden (Q : ℕ → Prop) (l : d≤N) :
    cuenta Q d ≤ cuenta Q N ∧ cuenta Q N≤cuenta Q d+(N-d) := by
  classical
  have a : (range d).filter Q ⊆ (range N).filter Q := filter_subset_filter Q (range_mono l)
  have t := card_filter_add_card_filter_not (s:=range d) Q
  have u := card_filter_add_card_filter_not (s:=range N) Q
  have b := card_le_card (filter_subset_filter (fun x=>¬Q x) (range_mono l))
  rw [card_range] at t u
  unfold cuenta
  exact ⟨card_le_card a,by omega⟩

theorem resto (Q : ℕ → Prop) (h : 0<d) (l : d≤N) :
    |media Q N-media Q d|≤((N-d:ℕ):ℝ)/N := by
  have g : 0<N := by omega
  obtain ⟨u,v⟩ := orden Q l
  have a : (cuenta Q d:ℝ)≤cuenta Q N := by exact_mod_cast u
  have b : (cuenta Q N:ℝ)≤cuenta Q d+((N:ℝ)-d) := by
    rw [←Nat.cast_sub l];exact_mod_cast v
  have c : (d:ℝ)≤N := by exact_mod_cast l
  have w : (cuenta Q d:ℝ)≤d := by exact_mod_cast menor Q d
  unfold media
  rw [Nat.cast_sub l,abs_sub_le_iff]
  constructor
  · field_simp
    linarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) d),
      mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) (cuenta Q d))]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) d),
      mul_le_mul_of_nonneg_right w (sub_nonneg.mpr c)]

theorem todo (h : 0<m) (g : Tendsto (fun n:ℕ=>media Q (m*n)) atTop (𝓝 μ)) :
    Tendsto (media Q) atTop (𝓝 μ) := by
  rw [Metric.tendsto_nhds] at g ⊢
  intro ε l
  have a : 0<ε/2 := by positivity
  obtain ⟨z,t⟩ := exists_nat_gt ((m:ℝ)/(ε/2))
  obtain ⟨k,v⟩ := eventually_atTop.mp (g (ε/2) a)
  refine eventually_atTop.mpr ⟨m*(k+1)+z,?_⟩
  intro N n
  have r : k+1≤N/m := (Nat.le_div_iff_mul_le h).mpr (by rw [mul_comm];omega)
  have u : 0<m*(N/m) := Nat.mul_pos h (by omega)
  have d := Nat.mul_div_le N m
  have c := resto Q u d
  have b : N-m*(N/m)<m := by
    have := Nat.mod_lt N h
    have := Nat.div_add_mod N m
    omega
  have s : (m:ℝ)/(ε/2)<N := t.trans_le (by exact_mod_cast (show z≤N by omega))
  have j : 0<N := by omega
  have y : ((N-m*(N/m):ℕ):ℝ)/N<ε/2 := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<N)).mpr
    rw [mul_comm (ε/2)]
    exact (show ((N-m*(N/m):ℕ):ℝ)<m by exact_mod_cast b).trans ((div_lt_iff₀ a).mp s)
  have f := v (N/m) (by omega)
  rw [Real.dist_eq] at f ⊢
  exact (abs_sub_le _ (media Q (m*(N/m))) _).trans_lt
    ((add_lt_add (c.trans_lt y) f).trans_eq (add_halves ε))

end CodexBMediaComun
#print axioms CodexBMediaComun.resto
#print axioms CodexBMediaComun.todo
