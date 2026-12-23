import CodexBSaldoRelativo

/- Codex B · Cada resto compatible tiene la misma proporción dentro
   de la clase, incluso tras fijar cualquier progresión del origen. -/
namespace CodexBClaseReloj
open CodexBSaldoRelativo CodexBDensidadGao CodexBClaseComun
open CodexBMediaComun CodexBPeriodicas CodexBDiscrepancia CodexBLeyClase
open Filter Topology
noncomputable section
variable {c m z r u : ℕ} {μ : ℝ}

theorem media (P : ℕ → Prop) : CodexBPromedioSigno.media (indicador P)=
    CodexBMediaComun.media P := by
  funext i
  exact CodexBDensidadGao.cuenta P i

theorem general (p : Coherente z c m) (l : 0<m) (q : Comun (Clase z) μ) (r i : ℕ) :
    Comun (Casilla z c m r i) (μ/m) := by
  have s : Tendsto (CodexBPromedioSigno.media (indicador (Clase z))) atTop (𝓝 μ) := by
    rw [media]
    simpa only [show sobre (Clase z) 0 1=Clase z by funext n;simp [sobre]] using q 0 1 (by decide)
  intro a b k
  rw [←media]
  exact CodexBRepartoReloj.progresiones (reloj z c m r) l (periodo z c m r)
    (particion p l r) s i a b k

def proporcion (P Q : ℕ → Prop) (a b n : ℕ) :=
  (CodexBPeriodicas.cuenta (sobre P a b) n:ℝ)/CodexBPeriodicas.cuenta (sobre Q a b) n

theorem relativa (p : Coherente z c m) (l : 0<m) (q : Comun (Clase z) μ)
    (v : 0<μ) (r i a b : ℕ) (k : 0<b) :
    Tendsto (proporcion (Casilla z c m r i) (Clase z) a b) atTop (𝓝 (1/(m:ℝ))) := by
  have f := (general p l q r i a b k).div (q a b k) v.ne'
  rw [div_right_comm,div_self v.ne'] at f
  apply f.congr'
  filter_upwards [eventually_ge_atTop 1] with n t
  exact div_div_div_cancel_right₀ (by exact_mod_cast (show n≠0 by omega) : (n:ℝ)≠0) _ _

theorem todas (h : 0<z) : ∃ μ, Comun (Clase z) μ ∧ 0<μ ∧
    ∀ c m, 0<m → Coherente z c m → ∀ r i,
      Comun (Casilla z c m r i) (μ/m) ∧ ∀ a b, 0<b →
        Tendsto (proporcion (Casilla z c m r i) (Clase z) a b) atTop (𝓝 (1/(m:ℝ))) := by
  obtain ⟨μ,q,v⟩ := positiva h
  exact ⟨μ,q,v,fun _ _ l p r i=>⟨general p l q r i,relativa p l q v r i⟩⟩

theorem vuelta (P : ℕ → Prop) (t : Respeta P) (a b : ℕ) (k : 0<b) :
    ∃ δ, Tendsto (CodexBDensidad.frecuencia P a b) atTop (𝓝 δ) ∧
      ∀ z c m, 0<z → 0<m → Coherente z c m → ∀ r i,
        Tendsto (condicionada P (Casilla z c m r i) a b) atTop (𝓝 δ) := by
  obtain ⟨δ,s,f⟩ := CodexBLeyClase.todas t a k
  refine ⟨δ,s,fun z c m v l p r i=>?_⟩
  obtain ⟨μ,q,g⟩ := positiva v
  exact f _ _ (general p l q r i) (by positivity)

end
end CodexBClaseReloj
#print axioms CodexBClaseReloj.general
#print axioms CodexBClaseReloj.relativa
#print axioms CodexBClaseReloj.todas
#print axioms CodexBClaseReloj.vuelta
