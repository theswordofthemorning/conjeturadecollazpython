import CodexBMezclaPeriodica

/- Codex B · Toda prueba invariante bajo copia se independiza
   asintóticamente de cada conjunto con densidad común en progresiones. -/
namespace CodexBIndependencia
open Filter Topology CodexBPeriodicas CodexBConteoUniforme CodexBDiscrepancia
open CodexBMediaComun CodexBMezclaPeriodica CodexBDensidad
variable {P B : ℕ → Prop} {k u r N : ℕ} {μ δ : ℝ}

noncomputable def conjunta (P B : ℕ → Prop) (r u : ℕ) :=
  media (Ambos (sobre (Pregunta P) r u) (sobre B r u))
noncomputable def conjuntaK (P B : ℕ → Prop) (r u k : ℕ) :=
  media (Ambos (sobre (Perfil P k) r u) (sobre B r u))

theorem rango (g : Comun B μ) : 0≤μ ∧ μ≤1 := by
  have a := g 0 1 (by decide)
  constructor
  · exact ge_of_tendsto a (Eventually.of_forall (fun n=>by unfold media;positivity))
  apply le_of_tendsto a
  refine (eventually_ge_atTop 1).mono (fun n h=>?_ )
  unfold media
  have w : (0:ℝ)<n := by exact_mod_cast h
  rw [div_le_iff₀ w,one_mul]
  exact_mod_cast menor _ n

theorem acuerdo (p : Respeta P) (l : 0<k) (h : 2^(16225*k)≤N)
    (g : 0<u) (r : ℕ) (B : ℕ → Prop) :
    |conjunta P B r u N-conjuntaK P B r u k N|≤(C r u:ℝ)/2^k := by
  let R := sobre (Fuera k) r u
  let A := Ambos (sobre (Pregunta P) r u) (sobre B r u)
  let D := Ambos (sobre (Perfil P k) r u) (sobre B r u)
  have a (x : ℕ) (q : ¬R x) : A x ↔ D x := and_congr_left' (coincide l p q).symm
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

theorem aproximacion_limite (p : Respeta P) (g : 0<u)
    (t : Tendsto (frecuencia P r u) atTop (𝓝 δ)) (l : 0<k) :
    |δ-aproximacion P r u k| ≤ (C r u:ℝ)/2^k :=
  le_of_tendsto (t.sub tendsto_const_nhds).abs
    ((eventually_ge_atTop _).mono (fun _ h=>error p l h g r))

theorem junta (p : Respeta P) (g : 0<u) (c : Comun B μ)
    (t : Tendsto (frecuencia P r u) atTop (𝓝 δ)) :
    Tendsto (conjunta P B r u) atTop (𝓝 (μ*δ)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  have h : 0<ε/2 := by positivity
  obtain ⟨k,l,v⟩ := pequeno r u h
  have q : Tendsto (conjuntaK P B r u k) atTop (𝓝 (μ*aproximacion P r u k)) := by
    unfold aproximacion a
    rw [←mul_div_assoc]
    exact mezcla (CodexBDiscrepancia.periodo (perfil P k) r u) (tamano l).1 (restringe c r g)
  have w := (Metric.tendsto_nhds.mp q (ε/2) h).and (eventually_ge_atTop (2^(16225*k)))
  refine w.mono (fun N m=>?_ )
  have b := m.1
  rw [Real.dist_eq] at b ⊢
  have z : |μ*aproximacion P r u k-μ*δ| ≤ (C r u:ℝ)/2^k := by
    obtain ⟨lo,hi⟩ := rango c
    rw [←mul_sub,abs_mul,abs_of_nonneg lo,abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) hi).trans (aproximacion_limite p g t l)
  have f := acuerdo p l m.2 g r B
  rw [mul_div_assoc,two_mul] at v
  exact (abs_sub_le _ (conjuntaK P B r u k N) _).trans_lt
    ((add_le_add f ((abs_sub_le _ (μ*aproximacion P r u k) _).trans
      (add_le_add b.le z))).trans_lt (by linarith only [v]))

end CodexBIndependencia
#print axioms CodexBIndependencia.rango
#print axioms CodexBIndependencia.acuerdo
#print axioms CodexBIndependencia.junta
