import CodexBLeyUniformeDatos

/- Codex B · Tras seleccionar una clase, las fracciones se dividen por
   su propio tamaño. Se conserva la uniformidad en todas las preguntas. -/
namespace CodexBSeleccionEnCadaClase
open Filter Topology CodexBPeriodicas CodexBDiscrepancia CodexBMediaComun
open CodexBDatosPeriodicos CodexBLeyDeUnaTabla CodexBLeyUniformeDatos
open CodexBMezclaPeriodica (Ambos)
variable {α : Type} {f : ℕ → α} {B : ℕ → Prop} {N : ℕ}
variable {δ : (α → Prop) → ℝ} {μ ε : ℝ}

noncomputable def dentro (f : ℕ → α) (B : ℕ → Prop) (A : α → Prop) (N : ℕ) :=
  (cuenta (Ambos (dato f A) B) N:ℝ)/cuenta B N

theorem relativa (h : 0<N) (f : ℕ → α) (B : ℕ → Prop) (A : α → Prop) :
    dentro f B A N=junta f B A N/media B N := by
  unfold dentro junta media
  exact (div_div_div_cancel_right₀ (by positivity : (N:ℝ)≠0) _ _).symm

theorem simple (c : Comun B μ) : Tendsto (media B) atTop (𝓝 μ) := by
  have e : sobre B 0 1=B := by funext x;simp [sobre]
  simpa only [e] using c 0 1 (by decide)

theorem condicionada (a : Aproximable f) (q : Ley f δ) (c : Comun B μ)
    (g : 0<μ) (e : 0<ε) :
    ∀ᶠ N in atTop, ∀ A, |dentro f B A N-δ A|<ε := by
  have v := simple c
  have w := v.eventually (lt_mem_nhds (show μ/2<μ by linarith))
  have t : 0<ε*μ/4 := by positivity
  have k := (Metric.tendsto_nhds.mp v _ t).and (universal a q c t)
  refine (w.and (k.and (eventually_ge_atTop 1))).mono ?_
  rintro N ⟨h,⟨r,u⟩,s⟩ A
  change μ/2<media B N at h
  rw [Real.dist_eq] at r
  have p : 0<media B N := (by positivity : 0<μ/2).trans h
  obtain ⟨lo,hi⟩ := unidad q A
  have b : |μ*δ A-media B N*δ A|<ε*μ/4 := by
    rw [←sub_mul,abs_mul,abs_of_nonneg lo,abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) hi).trans_lt r
  rw [relativa s,div_sub' p.ne',abs_div,abs_of_pos p,div_lt_iff₀ p]
  exact (abs_sub_le _ (μ*δ A) _).trans_lt
    (by linarith only [b,u A,mul_lt_mul_of_pos_left h e])

theorem lectura (a : Aproximable f) (q : Ley f δ) (c : Comun B μ)
    (g : 0<μ) (A : α → Prop) : Tendsto (dentro f B A) atTop (𝓝 (δ A)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  exact (condicionada a q c g e).mono (fun N t=>by rw [Real.dist_eq];exact t A)

end CodexBSeleccionEnCadaClase

#print axioms CodexBSeleccionEnCadaClase.simple
#print axioms CodexBSeleccionEnCadaClase.condicionada
#print axioms CodexBSeleccionEnCadaClase.lectura
