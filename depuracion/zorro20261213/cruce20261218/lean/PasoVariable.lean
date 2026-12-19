import PrecioMovil

/-!
  El logaritmo del ancho de bloque es o(√log N).
  Tanto la anchura como la elección interior pueden depender de N.
-/
namespace Seleccion
open Finset Filter Topology CollatzLocal CollatzLocal.Power CollatzLocal.Narrow.TailDensity
open CollatzLocal.Descent Auditoria Auditoria.Arbol TresPistas
open scoped Classical
noncomputable section
local notation "ℓ" => Ritmo.rango
variable {M N k C x y a b d : ℕ} {U V F : ℕ → Prop} {p : ℝ} {r : ℕ → ℕ}
variable {A : ℕ → ℕ} {R : ℕ → ℕ → ℕ}

def Ligera (A : ℕ → ℕ) := (∀ N, 0<A N) ∧
  Tendsto (fun N => (bits (A N):ℝ)/Real.sqrt (ℓ N)) atTop (𝓝 0)

def Elige (A : ℕ → ℕ) (R : ℕ → ℕ → ℕ) := ∀ N i, R N i < A N

def indice (C N : ℕ) := ℓ N/(2*C)

theorem crece_indice (hc : 1≤C) : Tendsto (indice C) atTop atTop := by
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [RelojesLibres.crece.eventually (eventually_ge_atTop (m*(2*C)))] with N hn
  exact (Nat.le_div_iff_mul_le (by omega : 0<2*C)).mpr hn

theorem cabe (C : ℕ) (hn : 0<N) : 2^(2*(C*indice C N)) ≤ N := by
  rw [←Nat.mul_assoc]
  exact (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)).trans
    (Nat.pow_log_le_self 2 hn.ne')

theorem raiz (hc : 1≤C) (h : 1 ≤ indice C N) :
    Real.sqrt (ℓ N) ≤ Real.sqrt (4*C)*Real.sqrt (indice C N) := by
  have hv : ℓ N ≤ 4*C*indice C N := by
    have ht : ℓ N < (2*C)*(indice C N+1) := Nat.lt_mul_div_succ _ (by omega)
    linarith only [ht,Nat.mul_le_mul_left (2*C) h]
  rw [←Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by exact_mod_cast hv)

theorem falla_cero (hc : 1≤C) (ha : Ligera A) :
    Tendsto (fun N => Listas.mu 1 (Listas.abanico (bits (A N))) (indice C N))
      atTop (𝓝 0) := by
  have hl := ha.2.const_mul (Real.sqrt (4*C)*Listas.L)
  rw [mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => Listas.mu_pos ..) ?_
  filter_upwards [(crece_indice hc).eventually (eventually_ge_atTop 1),
    RelojesLibres.crece.eventually (eventually_ge_atTop 1)] with N hi hn
  have h0 : 0<Real.sqrt (ℓ N) := by positivity
  rw [←mul_div_assoc,le_div_iff₀ h0,mul_comm]
  refine (mul_le_mul_of_nonneg_right (raiz hc hi) (Listas.mu_pos ..)).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Listas.superior_una (by unfold bits; omega) _)
    (Real.sqrt_nonneg _)

theorem gratis (hc : 1≤C) (ha : Ligera A) :
    Tendsto (fun N => coste C (A N) N (indice C N)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => 2/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun N => C*indice C N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left _ hc) (crece_indice hc)
  have h2 : Tendsto (fun N => 1/(2:ℝ)^(C*indice C N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp hu)
  simpa only [coste,mul_zero,add_zero] using (h1.add h2).add ((falla_cero hc ha).const_mul 2)

end
#print axioms crece_indice
#print axioms cabe
#print axioms raiz
#print axioms falla_cero
#print axioms gratis
end Seleccion
