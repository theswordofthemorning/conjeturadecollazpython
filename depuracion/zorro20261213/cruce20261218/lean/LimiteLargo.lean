import ProgresionLarga

/-! Una sola cota inferior para todos los pasos y residuos admisibles.
  L puede elegirse antes del tamaño de la muestra. -/
namespace Longitud
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open Salidas Reinicios
open scoped Classical
noncomputable section
variable {p q : Pt} {x P : ℝ} {n j a b w r k N m t : ℕ}
variable {C i d u z : ℕ} {U V F : ℕ → Prop}
open Auditoria Auditoria.Arbol Filter Topology
open CollatzLocal CollatzLocal.Descent CollatzLocal.Narrow.TailDensity
open CollatzLocal.Power
local notation "ℓ" => Ritmo.rango
variable {L M : ℕ} {ρ ε π : ℝ}

def Todas (V : ℕ → Prop) (π : ℝ) := ∀ ε : ℝ, 0<ε →
  ∃ L : ℕ, 0<L ∧ ∀ᶠ N in atTop, ∀ M b, 0<M → M≤2^bits L N → b≤2^bits L N →
    |mide V N M b-π| < ε

theorem crecen (hL : 0<L) : Tendsto (bits L) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [RelojesLibres.crece.eventually (eventually_ge_atTop (n*L))] with N hn
  exact (Nat.le_div_iff_mul_le hL).mpr hn

theorem gastos (hc : 1≤C) (hg : Grande C L ρ) (he : 0<ρ) :
    ∀ᶠ N in atTop, let n := bits L N
                    let m := resto C N
                    1≤n ∧ 0<m ∧ 2^(2*(C*plazo n m)) ≤ N ∧
                      1/(2:ℝ)^(C*plazo n m)+2*K*Real.sqrt n/m < 2*ρ := by
  have hL := lt_of_lt_of_le (by omega : 0<1040*C) hg.1
  have hu : Tendsto (fun N => 1/(2:ℝ)^bits L N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (crecen hL))
  filter_upwards [(crecen hL).eventually (eventually_ge_atTop 1),
    hu.eventually (gt_mem_nhds he)] with N hn hp
  obtain ⟨hm,hh⟩ := rango_resto (maximo hc hg) hn
  refine ⟨hn,hm,hh,?_⟩
  have h1 : 1/(2:ℝ)^(C*plazo (bits L N) (resto C N)) < ρ :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (le_trans (by unfold plazo;omega) (Nat.le_mul_of_pos_left _ hc)))) hp
  rw [two_mul ρ]
  exact add_lt_add_of_lt_of_le h1 (chico hc hg he hm)

theorem inferior (hf : Pasa C U V) (hc : 1≤C) (hg : Grande C L (ε/4)) (he : 0<ε)
    (hu : Tendsto (proportion U) atTop (𝓝 π)) :
    ∀ᶠ N in atTop, ∀ M b, 0<M → M≤2^bits L N → b≤2^bits L N →
      π-ε < mide V N M b := by
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (hu.eventually
    (lt_mem_nhds (show π-ε/2 < π from sub_lt_self _ (half_pos he))))
  filter_upwards [gastos hc hg (by positivity),eventually_ge_atTop Y] with N hn hN
  intro M b hM h1 hb
  obtain ⟨h2,hm,ht,hi⟩ := hn
  obtain ⟨X,hX,h⟩ := progresion hf hc h2 hm ht hM h1 hb
  have hu' : π-ε/2 < proportion U X := hY X (hN.trans hX)
  linarith only [hi,h,hu']

theorem llena (hf : Pasa C U V) (hc : 1≤C)
    (hu : Tendsto (proportion U) atTop (𝓝 1)) : Todas V 1 := by
  intro ε he
  obtain ⟨L,hg⟩ := existe C (show 0<ε/4 by positivity)
  refine ⟨L,by have := hg.1;omega,?_⟩
  filter_upwards [inferior hf hc hg he hu,eventually_gt_atTop (0:ℕ)] with N hn hp
  intro M b hM h1 hb
  have hv : mide V N M b ≤ 1 := by
    unfold mide proportion
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (card_filter_le _ _).trans_eq (card_range N)
  rw [abs_lt]
  constructor <;> linarith only [hn M b hM h1 hb,he,hv]

end
#print axioms crecen
#print axioms gastos
#print axioms inferior
#print axioms llena
end Longitud
