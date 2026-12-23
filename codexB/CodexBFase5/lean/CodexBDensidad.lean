import CodexBDiscrepancia
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy

/- Codex B · Densidad natural efectiva en cada progresión, con un mismo
   error para todas las preguntas invariantes bajo copia de la zona. -/
namespace CodexBDensidad
open Filter Topology CodexBPeriodicas CodexBConteoUniforme CodexBDiscrepancia
variable {P : ℕ → Prop} {k u r N : ℕ}

noncomputable def frecuencia (P : ℕ → Prop) (r u N : ℕ) : ℝ := n P r u N / (N : ℝ)
noncomputable def aproximacion (P : ℕ → Prop) (r u k : ℕ) : ℝ := a P r u k / (M k : ℝ)
def C (r u : ℕ) := 29770*(r+u)+1

theorem fracciones {v w e N t m : ℕ} (s : Cerca (v*m*t) (w*N*t) (e*N*m))
    (hn : 0<N) (hm : 0<m) (ht : 0<t) :
    |(v : ℝ)/N-(w : ℝ)/m|≤(e : ℝ)/t := by
  have l : (v:ℝ)*m*t≤(w:ℝ)*N*t+(e:ℝ)*N*m := by exact_mod_cast s.1
  have q : (w:ℝ)*N*t≤(v:ℝ)*m*t+(e:ℝ)*N*m := by exact_mod_cast s.2
  rw [abs_sub_le_iff]
  constructor <;> field_simp <;> linarith only [l,q]

theorem error (p : Respeta P) (l : 0<k) (h : 2^(16225*k)≤N) (g : 0<u) (r : ℕ) :
    |frecuencia P r u N-aproximacion P r u k|≤(C r u : ℝ)/2^k := by
  have j : 0<N := lt_of_lt_of_le (by positivity) h
  have z : 29770*(r+u*N)+N≤C r u*N := by
    unfold C
    linarith only [Nat.le_mul_of_pos_right r j]
  obtain ⟨s,t⟩ := uniforme p l h g r
  have q := Nat.mul_le_mul_right (M k) z
  have f : Cerca (n P r u N*M k*2^k) (a P r u k*N*2^k) (C r u*N*M k) :=
    ⟨s.trans (Nat.add_le_add_left q _),t.trans (Nat.add_le_add_left q _)⟩
  simpa [frecuencia,aproximacion] using fracciones f j (tamano l).1 (by positivity)

theorem pequeno (r u : ℕ) {ε : ℝ} (t : 0<ε) :
    ∃ k : ℕ, 0<k ∧ (2:ℝ)*C r u/2^k < ε := by
  obtain ⟨j,h⟩ := exists_nat_gt ((2:ℝ)*C r u/ε)
  have m : (j:ℝ)<2^(j+1) := by
    have k := Nat.lt_pow_self (n:=j+1) (a:=2) (by decide)
    exact_mod_cast (show j<2^(j+1) by omega)
  refine ⟨j+1,by omega,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm ε]
  exact (div_lt_iff₀ t).mp (h.trans m)

theorem dos (p : Respeta P) (l : 0<k) (h : 2^(16225*k)≤N)
    (g : 0<u) (r : ℕ) {t : ℕ} (f : 2^(16225*k)≤t) :
    |frecuencia P r u N-frecuencia P r u t|≤(2:ℝ)*C r u/2^k := by
  apply (abs_sub_le _ (aproximacion P r u k) _).trans
  rw [abs_sub_comm (aproximacion _ _ _ _),mul_div_assoc,two_mul]
  exact add_le_add (error p l h g r) (error p l f g r)

theorem ley (p : Respeta P) (r : ℕ) (g : 0<u) :
    ∃ δ : ℝ, Tendsto (frecuencia P r u) atTop (𝓝 δ) ∧
      ∀ k, 0<k → ∀ N, 2^(16225*k)≤N →
        |frecuencia P r u N-δ|≤(2:ℝ)*C r u/2^k := by
  have c : CauchySeq (frecuencia P r u) := by
    rw [Metric.cauchySeq_iff]
    intro ε t
    obtain ⟨k,l,h⟩ := pequeno r u t
    refine ⟨2^(16225*k),fun m f n' b=>?_⟩
    rw [Real.dist_eq]
    exact (dos p l f g r b).trans_lt h
  obtain ⟨δ,v⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨δ,v,fun k l N h=>?_⟩
  apply le_of_tendsto ((tendsto_const_nhds (x:=frecuencia P r u N)).sub v).abs
  exact (eventually_ge_atTop _).mono (fun _ b=>dos p l h g r b)

end CodexBDensidad
#print axioms CodexBDensidad.error
#print axioms CodexBDensidad.dos
#print axioms CodexBDensidad.ley
