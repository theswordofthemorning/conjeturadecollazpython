import CodexBTresReglas
import CodexBLeyClase

/- Codex B · El conjunto donde las tres lecturas del recorrido
   completo no coinciden es escaso, con una misma estimación
   válida cualquiera que sea la pregunta que se haga después. -/
namespace CodexBDensidadTriple
open Filter Finset Topology CodexBTresReglas CodexBFila CodexBPeriodicas
open CodexBConteoUniforme CodexBDiscrepancia CodexBMediaComun CodexBIndependencia
open CodexBMezclaPeriodica CodexBDensidad CodexBLeyClase
variable {S : Finset ℕ} {k r u N : ℕ} {P Q B : ℕ → Prop} {δ μ : ℝ}

def Igual (P Q : ℕ → Prop) := ∀ x, Admite x → Tres x → (P x ↔ Q x)

theorem pocas (l : 0<k) (h : 2^(16225*k)≤N)
    (t : ∀ x∈S, x<N ∧ Admite x ∧ ¬Tres x) :
    S.card*2^k≤29770*N := by
  apply CodexBConteoUniforme.global l h
  intro x q
  obtain ⟨a,p,f⟩ := t x q
  exact ⟨a,p,fun e=>f (modelo e)⟩

theorem error (p : Igual P Q) (l : 0<k) (h : 2^(16225*k)≤N)
    (g : 0<u) (r : ℕ) (B : ℕ → Prop) :
    |conjunta P B r u N-conjunta Q B r u N|≤(C r u:ℝ)/2^k := by
  let R := sobre (Fuera k) r u
  let A := Ambos (sobre (Pregunta P) r u) (sobre B r u)
  let D := Ambos (sobre (Pregunta Q) r u) (sobre B r u)
  have a (x : ℕ) (q : ¬R x) : A x ↔ D x := by
    apply and_congr_left'
    exact and_congr_right (fun m=>p _ m (modelo (K:=52*(52*k)) (H:=78*(52*k))
      (of_not_not (fun f=>q ⟨m,f⟩))))
  have v := aproxima (P:=A) (Q:=D) (R:=R)
    (fun x t=>or_iff_not_imp_right.mpr (fun q=>(a x q).mp t)) N
  have w := aproxima (P:=D) (Q:=A) (R:=R)
    (fun x t=>or_iff_not_imp_right.mpr (fun q=>(a x q).mpr t)) N
  have j : 0<N := lt_of_lt_of_le (by positivity) h
  have e : cuenta R N*2^k ≤ C r u*N := by
    apply (errores l h g r).trans
    unfold C
    linarith only [Nat.le_mul_of_pos_right r j,Nat.zero_le N]
  have b : Cerca (cuenta A N*N*2^k) (cuenta D N*N*2^k) (C r u*N*N) := by
    constructor <;> linarith only [Nat.mul_le_mul_right N e,
      Nat.mul_le_mul_right (N*2^k) v,Nat.mul_le_mul_right (N*2^k) w]
  change |(cuenta A N:ℝ)/N-(cuenta D N:ℝ)/N|≤_
  simpa using fracciones b j j (by positivity)

theorem traslada (p : Igual P Q) (g : 0<u)
    (t : Tendsto (conjunta P B r u) atTop (𝓝 δ)) :
    Tendsto (conjunta Q B r u) atTop (𝓝 δ) := by
  rw [Metric.tendsto_nhds] at t ⊢
  intro ε e
  have h : 0<ε/2 := by positivity
  obtain ⟨k,l,v⟩ := pequeno r u e
  refine ((t _ h).and (eventually_ge_atTop (2^(16225*k)))).mono ?_
  rintro N ⟨a,b⟩
  have f := error p l b g r B
  rw [Real.dist_eq] at a ⊢
  rw [abs_sub_comm] at f
  rw [mul_div_assoc,two_mul] at v
  exact (abs_sub_le _ (conjunta P B r u N) _).trans_lt (by linarith)

theorem libre (P : ℕ → Prop) (r u : ℕ) :
    conjunta P (fun _=>True) r u=frecuencia P r u := by
  funext N
  unfold conjunta Ambos media frecuencia n sobre
  simp

theorem juntas (p : Respeta P) (q : Igual P Q) (g : 0<u)
    (t : Tendsto (frecuencia P r u) atTop (𝓝 δ)) :
    Tendsto (frecuencia Q r u) atTop (𝓝 δ) ∧
      ∀ B μ, Comun B μ → 0<μ → Tendsto (condicionada Q B r u) atTop (𝓝 δ) := by
  constructor
  · rw [←libre] at t ⊢
    exact traslada q g t
  intro B μ c e
  have v := (traslada q g (junta p g c t)).div (c r u g) e.ne'
  rw [mul_div_cancel_left₀ _ e.ne'] at v
  apply v.congr'
  refine (eventually_ge_atTop 1).mono (fun N h=>?_ )
  exact div_div_div_cancel_right₀ (by exact_mod_cast (show N≠0 by omega) : (N:ℝ)≠0) _ _

end CodexBDensidadTriple

#print axioms CodexBDensidadTriple.pocas
#print axioms CodexBDensidadTriple.error
#print axioms CodexBDensidadTriple.juntas

