import CodexBLeyDeUnaTabla

/- Codex B · Una única ley para cualquier regla de decisión sobre los
   datos. El corte a partir del cual vale el margen no depende de la
   regla. Sí puede depender de la clase y de los datos observados. -/
namespace CodexBLeyUniformeDatos
open Filter Topology CodexBPeriodicas CodexBMediaComun
open CodexBDatosPeriodicos CodexBLeyDeUnaTabla
open CodexBIndependencia (rango)
variable {α : Type} {f g : ℕ → α} {B : ℕ → Prop} {m : ℕ}
variable {δ : (α → Prop) → ℝ} {μ ε : ℝ}

def Ley (f : ℕ → α) (δ : (α → Prop) → ℝ) :=
  ∀ A, Tendsto (freq f A) atTop (𝓝 (δ A))

theorem normal (l : 0<m) (p : Tabla m g) (e : 0<ε) (v : Ajuste f g ε) :
    ∀ᶠ N in atTop, ∀ A, |freq f A N-freq g A m|<2*ε := by
  simpa only [total,one_mul] using pronostico l p comunes e v

theorem existe (a : Aproximable f) : ∃ δ, Ley f δ := by
  have c (A : α → Prop) : CauchySeq (freq f A) := by
    rw [Metric.cauchySeq_iff]
    intro ε h
    have w : 0<ε/4 := by positivity
    obtain ⟨m,g,l,p,v⟩ := a (ε/4) w
    obtain ⟨n,t⟩ := eventually_atTop.mp (normal l p w v)
    refine ⟨n,fun s b u q=>?_⟩
    rw [Real.dist_eq]
    apply (abs_sub_le _ (freq g A m) _).trans_lt
    rw [abs_sub_comm (freq g A m) (freq f A u)]
    linarith only [t s b A,t u q A]
  choose δ H using fun A=>cauchySeq_tendsto_of_complete (c A)
  exact ⟨δ,H⟩

theorem margen (l : 0<m) (p : Tabla m g) (e : 0<ε)
    (v : Ajuste f g ε) (q : Ley f δ) (A : α → Prop) :
    |δ A-freq g A m|≤2*ε := by
  apply le_of_tendsto ((q A).sub tendsto_const_nhds).abs
  exact (normal l p e v).mono (fun _ t=>(t A).le)

theorem unidad (q : Ley f δ) (A : α → Prop) : 0≤δ A ∧ δ A≤1 := by
  constructor
  · apply ge_of_tendsto (q A)
    exact Eventually.of_forall (fun N=>by unfold freq media;positivity)
  apply le_of_tendsto (q A)
  refine (eventually_ge_atTop 1).mono (fun N t=>?_)
  have b : 0<(N:ℝ) := by exact_mod_cast t
  rw [freq,media,div_le_iff₀ b,one_mul]
  exact_mod_cast menor _ N

theorem universal (a : Aproximable f) (q : Ley f δ) (c : Comun B μ) (e : 0<ε) :
    ∀ᶠ N in atTop, ∀ A, |junta f B A N-μ*δ A|<ε := by
  have w : 0<ε/4 := by positivity
  obtain ⟨m,g,l,p,v⟩ := a (ε/4) w
  obtain ⟨lo,hi⟩ := rango c
  refine (pronostico l p c w v).mono (fun N h A=>?_)
  have s : |μ*freq g A m-μ*δ A|≤2*(ε/4) := by
    rw [←mul_sub,abs_mul,abs_of_nonneg lo,abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) hi).trans (margen l p w v q A)
  exact (abs_sub_le _ (μ*freq g A m) _).trans_lt (by linarith only [h A,s])

theorem absoluta (a : Aproximable f) (q : Ley f δ) (e : 0<ε) :
    ∀ᶠ N in atTop, ∀ A, |freq f A N-δ A|<ε := by
  simpa only [total,one_mul] using universal a q comunes e

theorem producto (a : Aproximable f) (q : Ley f δ) (c : Comun B μ) (A : α → Prop) :
    Tendsto (junta f B A) atTop (𝓝 (μ*δ A)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  exact (universal a q c e).mono (fun N t=>by rw [Real.dist_eq];exact t A)

end CodexBLeyUniformeDatos

#print axioms CodexBLeyUniformeDatos.existe
#print axioms CodexBLeyUniformeDatos.margen
#print axioms CodexBLeyUniformeDatos.unidad
#print axioms CodexBLeyUniformeDatos.universal
#print axioms CodexBLeyUniformeDatos.producto
