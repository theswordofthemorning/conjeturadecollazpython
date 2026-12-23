import CodexBPocosGrupos
import CodexBMediaComun

/- Codex B · Con cualquier paso fijo, en intervalos trasladados
   a voluntad, una cantidad sublineal de componentes cubre una
   fracción que tiende a cero. Sin hipótesis de convergencia. -/
namespace CodexBDensidadDeLosGrupos
open Finset Filter Topology
open CodexBPocosGrupos (cuenta cubre tasa dentro real)
open CodexBCorteObligado (L)
open CodexBDiscrepancia (sobre)
open CodexBMediaComun (Comun media)
open CodexBRedDePlazo (grupo)
open scoped Classical
variable {ε : ℝ} {D u : ℕ}

theorem uniforme (e : 0<ε) :
    ∃ δ:ℝ, 0<δ ∧ ∀ (D a N : ℕ) (F : Finset ℕ), D≤44 →
      1+(#F:ℝ)≤δ*N → (cuenta D a N F:ℝ)<ε*N := by
  obtain ⟨n,g⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one dentro.1 dentro.2).eventually_lt_const
    (half_pos e)).exists
  have b : 0<(L:ℝ)^n := by
    have : 0<(L:ℝ) := by exact_mod_cast (by decide : 0<L)
    positivity
  refine ⟨(ε/2)/(L:ℝ)^n,by positivity,fun D a N F l p=>?_⟩
  have v : 0<(N:ℝ) := by
    by_contra! h
    have t := mul_nonpos_of_nonneg_of_nonpos (show 0≤ε/2/(L:ℝ)^n by positivity) h
    linarith [Nat.cast_nonneg (α:=ℝ) (#F)]
  have w := mul_le_mul_of_nonneg_right p b.le
  rw [mul_right_comm (ε/2/_),div_mul_cancel₀ _ b.ne'] at w
  linarith only [real l a N n F,w,mul_lt_mul_of_pos_right g v]

theorem salto (D a N : ℕ) (F : Finset ℕ) (p : 0<u) :
    CodexBPeriodicas.cuenta (sobre (cubre D F) a u) N≤cuenta D a (u*N) F := by
  apply Finset.card_le_card_of_injOn (fun x=>u*x)
  · intro x h
    obtain ⟨l,g⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp l) p),g⟩
  exact fun _ _ _ _ e=>Nat.eq_of_mul_eq_mul_left p e

theorem con_paso (p : 0<u) (e : 0<ε) :
    ∃ δ:ℝ, 0<δ ∧ ∀ (D a N : ℕ) (F : Finset ℕ), D≤44 →
      1+(#F:ℝ)≤δ*N → media (sobre (cubre D F) a u) N<ε := by
  have v : 0<(u:ℝ) := by exact_mod_cast p
  obtain ⟨δ,g,q⟩ := uniforme (div_pos e v)
  refine ⟨δ*u,by positivity,fun D a N F l b=>?_⟩
  have c : 0<(N:ℝ) := by
    by_contra! h
    have t := mul_nonpos_of_nonneg_of_nonpos (show 0≤δ*(u:ℝ) by positivity) h
    linarith [Nat.cast_nonneg (α:=ℝ) (#F)]
  have z := q D a (u*N) F l (by rw [Nat.cast_mul,←mul_assoc];exact b)
  rw [Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ v.ne'] at z
  exact (div_lt_iff₀ c).mpr (lt_of_le_of_lt (Nat.cast_le.mpr (salto D a N F p)) z)

theorem cero (l : D≤44) (F : Finset ℕ) : Comun (cubre D F) 0 := by
  intro a u p
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨δ,g,q⟩ := con_paso p e
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((1+(#F:ℝ))/δ))] with N b
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤media _ _ by unfold media;positivity)]
  exact q D a N F l (by rw [mul_comm];exact (div_le_iff₀ g).mp b)

theorem uno (l : D≤44) (z : ℕ) : Comun (fun x=>grupo D x z) 0 := by
  have f : (fun x=>grupo D x z)=cubre D {z} := by
    funext x;apply propext
    simp [cubre]
  rw [f]
  exact cero l _

end CodexBDensidadDeLosGrupos
#print axioms CodexBDensidadDeLosGrupos.uniforme
#print axioms CodexBDensidadDeLosGrupos.con_paso
#print axioms CodexBDensidadDeLosGrupos.cero
#print axioms CodexBDensidadDeLosGrupos.uno
