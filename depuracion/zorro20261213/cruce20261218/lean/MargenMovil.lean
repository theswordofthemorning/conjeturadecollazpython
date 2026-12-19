import ReservaMovil
import Disyuncion

/-! Si el presupuesto de bits es sublineal, el margen es sublineal
  también. En particular sirve la lista móvil de las dos familias. -/
namespace Escalas
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power RelojesLibres Auditoria Ritmo
open scoped Classical
noncomputable section
variable {a b c d u x y h k H i j : ℕ} {S : Finset ℕ}
open Filter Topology Fuse Fuse.Linear TresPistas
variable {ε : ℝ} {f : ℕ → ℕ} {p q : Pt}

def corto (f : ℕ → ℕ) := Tendsto (fun k : ℕ => (f k:ℝ)/k) atTop (𝓝 0)

theorem inverso : Tendsto (fun k : ℕ => (1:ℝ)/k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem sublineal_margen (hp : corto f) :
    Tendsto (fun k : ℕ => margenH (f k) k/k) atTop (𝓝 0) := by
  unfold corto at hp
  have h1 := hp.add inverso
  have h2 := (tendsto_const_nhds (x:=(1:ℝ))).add h1
  have h3 := (Real.continuous_sqrt.tendsto _).comp (h1.mul h2)
  have h4 := (h3.const_mul 400).add (h1.const_mul 4000000000)
  simp only [add_zero,zero_mul,Real.sqrt_zero,mul_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  dsimp only [Function.comp_apply,margenH,limite,radio]
  push_cast
  rw [show ((f k:ℝ)/k+1/k)*(1+((f k:ℝ)/k+1/k)) =
    (((f k:ℝ)+1)*((k:ℝ)+1+f k))/(k:ℝ)^2 by field_simp; ring,
    Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
  ring

theorem incluye (hp : corto f) (he : 0<ε) :
    ∀ᶠ u : ℕ in atTop, 55*E (f (rango u)) u ≤ ε*Real.log u := by
  have hr := ((sublineal_margen hp).comp crece).eventually (gt_mem_nhds
    (show (0:ℝ)<ε/110 by positivity))
  filter_upwards [hr,eventually_gt_atTop (0:ℕ),crece.eventually (eventually_gt_atTop 0)]
    with u h hu hv
  change E (f (rango u)) u / (rango u:ℝ) < ε/110 at h
  rw [div_lt_iff₀ (by positivity)] at h
  have hl := mul_le_mul_of_nonneg_left (show (0.5:ℝ) ≤ Real.log 2 by
    linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) (rango u))
  linarith only [mul_le_mul_of_nonneg_left (hl.trans (superior hu)) he.le,h]

theorem corto_tam : corto Listas.tam := by
  have hs := (Real.continuous_sqrt.tendsto _).comp inverso
  rw [Real.sqrt_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  have he : Listas.tam k ^ 2 ≤ k := by
    unfold Listas.tam
    rw [←pow_mul]
    refine le_trans ?_ (Listas.inferior k hk)
    apply Nat.pow_le_pow_right (by decide)
    omega
  dsimp only [Function.comp_apply]
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,sq (k:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (by positivity)

def bitsLista (k : ℕ) := rango k+1+2*Listas.tam k+1
def paso (u : ℕ) := bitsLista (rango u)
def margenLista (u : ℕ) := E (paso u) u

theorem corta : corto bitsLista := by
  have hl := corto_tam
  unfold corto at hl
  have hr := (pequeno.add (hl.const_mul 2)).add inverso
  simp only [mul_zero,add_zero] at hr
  exact hr.congr (fun k => by unfold bitsLista; push_cast; ring)

theorem admite_lista (hu : 0<u) : admite (paso u) u := by
  refine ⟨Nat.succ_pos _,hu,?_⟩
  exact (Nat.lt_pow_succ_log_self (by decide : 1<2) (rango u)).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold paso bitsLista Ritmo.rango; omega))

theorem lista_coef (hp : p ∈ Listas.formas (rango u)) :
    coef (paso u) (3^p.1) p.2 := by
  obtain ⟨hp,hq⟩ := Listas.miembro.mp hp
  let n := Listas.tam (rango u)
  have h1 : 3^p.1 ≤ 2^(2*n) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_right (by decide) hp).trans (Nat.pow_le_pow_left (by decide) _)
  have h2 : 2^n ≤ 2^(2*n) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2*n+1≤paso u := by unfold n paso bitsLista; omega
  refine ⟨by positivity,le_trans ?_ (Nat.pow_le_pow_right (by decide) h3)⟩
  rw [pow_succ]
  change p.2 < 2^n at hq
  omega

end
#print axioms sublineal_margen
#print axioms incluye
#print axioms corto_tam
#print axioms corta
#print axioms admite_lista
#print axioms lista_coef
end Escalas
