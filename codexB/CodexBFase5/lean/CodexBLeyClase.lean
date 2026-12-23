import CodexBIndependencia

/- Codex B · La distribución de una vuelta es la misma al seleccionar
   una clase con densidad común positiva en todas las progresiones. -/
namespace CodexBLeyClase
open Filter Topology CodexBPeriodicas CodexBDiscrepancia CodexBMediaComun
open CodexBDensidad CodexBMezclaPeriodica CodexBIndependencia CodexBLeyVuelta
variable {P B : ℕ → Prop} {u r : ℕ} {δ μ : ℝ}

noncomputable def condicionada (P B : ℕ → Prop) (r u N : ℕ) : ℝ :=
  (cuenta (Ambos (sobre (Pregunta P) r u) (sobre B r u)) N:ℝ) / cuenta (sobre B r u) N

theorem igual (p : Respeta P) (g : 0<u) (c : Comun B μ) (e : 0<μ)
    (t : Tendsto (frecuencia P r u) atTop (𝓝 δ)) :
    Tendsto (condicionada P B r u) atTop (𝓝 δ) := by
  have v := (junta p g c t).div (c r u g) e.ne'
  rw [mul_div_cancel_left₀ _ e.ne'] at v
  apply v.congr'
  refine (eventually_ge_atTop 1).mono (fun N h=>?_ )
  exact div_div_div_cancel_right₀ (by exact_mod_cast (show N≠0 by omega) : (N:ℝ)≠0) _ _

theorem todas (p : Respeta P) (r : ℕ) (g : 0<u) :
    ∃ δ, Tendsto (frecuencia P r u) atTop (𝓝 δ) ∧
      ∀ B μ, Comun B μ → 0<μ → Tendsto (condicionada P B r u) atTop (𝓝 δ) := by
  obtain ⟨δ,t,_⟩ := CodexBDensidad.ley p r g
  exact ⟨δ,t,fun _ _ c e=>igual p g c e t⟩

theorem formas (A : Forma → Prop) (r : ℕ) (g : 0<u) :
    ∃ δ, Tendsto (frecuencia (fun x=>A (forma x)) r u) atTop (𝓝 δ) ∧
      ∀ B μ, Comun B μ → 0<μ →
        Tendsto (condicionada (fun x=>A (forma x)) B r u) atTop (𝓝 δ) := by
  apply todas _ r g
  exact fun _ _ p w=>by rw [comun p w]

end CodexBLeyClase
#print axioms CodexBLeyClase.igual
#print axioms CodexBLeyClase.todas
#print axioms CodexBLeyClase.formas
