import CodexBSeleccionEnCadaClase

/- Codex B · Si las entradas se aproximan con tablas y la respuesta
   tiene densidad común en progresiones, se puede elegir una regla
   nueva en cada corte. Su error mínimo tiende al de la mejor constante. -/
namespace CodexBReglasDeDecision
open Finset Filter Topology CodexBDatosPeriodicos CodexBLeyDeUnaTabla
open CodexBLeyUniformeDatos CodexBSeleccionEnCadaClase CodexBMediaComun
open CodexBPeriodicas CodexBMezclaPeriodica
open scoped Classical
variable {α : Type} {f : ℕ → α} {B : ℕ → Prop} {μ ε : ℝ}
variable {δ : (α → Prop) → ℝ}

def discrepa (B P : ℕ → Prop) (x : ℕ) := ¬(P x ↔ B x)
noncomputable def coste (f : ℕ → α) (B : ℕ → Prop) (A : α → Prop) :=
  media (discrepa B (dato f A))

theorem balance (B P : ℕ → Prop) (N : ℕ) :
    cuenta (discrepa B P) N+2*cuenta (Ambos P B) N=cuenta B N+cuenta P N := by
  simp only [cuenta,card_filter,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases p : P i <;> by_cases b : B i <;> simp [discrepa,Ambos,b,p]

theorem exacta (f : ℕ → α) (B : ℕ → Prop) (A : α → Prop) (N : ℕ) :
    coste f B A N=media B N+freq f A N-2*junta f B A N := by
  have h : (cuenta (discrepa B (dato f A)) N:ℝ)+2*cuenta (Ambos (dato f A) B) N=
      cuenta B N+cuenta (dato f A) N := by exact_mod_cast balance B (dato f A) N
  unfold coste freq junta media
  rw [←mul_div_assoc,←add_div,←sub_div,←h,add_sub_cancel_right]

theorem lectura (a : Aproximable f) (q : Ley f δ) (c : Comun B μ) (e : 0<ε) :
    ∀ᶠ N in atTop, ∀ A, |coste f B A N-((1-δ A)*μ+δ A*(1-μ))|<ε := by
  have h : 0<ε/4 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp (simple c) _ h,absoluta a q h,
    universal a q c h] with N t p r
  intro A
  rw [Real.dist_eq] at t
  rw [exacta,abs_lt]
  obtain ⟨u,v⟩ := abs_lt.mp t
  obtain ⟨w,x⟩ := abs_lt.mp (p A)
  obtain ⟨y,z⟩ := abs_lt.mp (r A)
  constructor <;> linarith only [u,v,w,x,y,z]

theorem minimo (q : Ley f δ) (A : α → Prop) (μ : ℝ) :
    min μ (1-μ)≤(1-δ A)*μ+δ A*(1-μ) := by
  obtain ⟨lo,hi⟩ := unidad q A
  calc
    _ = (1-δ A)*min μ (1-μ)+δ A*min μ (1-μ) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hi))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) lo)

theorem pared (a : Aproximable f) (c : Comun B μ) (e : 0<ε) :
    ∀ᶠ N in atTop, ∀ A, min μ (1-μ)-ε<coste f B A N := by
  obtain ⟨δ,q⟩ := existe a
  refine (lectura a q c e).mono (fun N t A=>?_)
  linarith only [(abs_lt.mp (t A)).1,minimo q A μ]

theorem afirma (f : ℕ → α) (B : ℕ → Prop) (N : ℕ) (l : 0<N) :
    coste f B (fun _=>True) N=1-media B N := by
  have v : discrepa B (dato f (fun _=>True))=(fun i=>¬B i) := by
    funext i
    simp [discrepa,dato]
  have t : (cuenta B N:ℝ)+cuenta (fun i=>¬B i) N=N := by
    have z : cuenta B N+cuenta (fun i=>¬B i) N=N := by
      simp only [cuenta,card_filter,←sum_add_distrib]
      have w : (∑ _i ∈ range N, 1 : ℕ)=N := by simp
      apply Eq.trans _ w
      apply sum_congr rfl
      intro i _
      by_cases h : B i <;> simp [h]
    exact_mod_cast z
  rw [coste,v,media,media]
  field_simp
  linarith only [t]

theorem niega (f : ℕ → α) (B : ℕ → Prop) (N : ℕ) :
    coste f B (fun _=>False) N=media B N := by
  have v : discrepa B (dato f (fun _=>False))=B := by
    funext i
    simp [discrepa,dato]
  rw [coste,v]

end CodexBReglasDeDecision

#print axioms CodexBReglasDeDecision.exacta
#print axioms CodexBReglasDeDecision.lectura
#print axioms CodexBReglasDeDecision.pared
#print axioms CodexBReglasDeDecision.afirma
#print axioms CodexBReglasDeDecision.niega
