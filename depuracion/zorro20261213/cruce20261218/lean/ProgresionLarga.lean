import ErrorPar

/-!
  Estimación simultánea en toda progresión de M positivo y comienzo b.
  Para una precisión dada basta un exponente fijo suficientemente pequeño
  en la longitud N de la muestra. Tanto M como b se dejan crecer.
-/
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

def mide (V : ℕ → Prop) (N M b : ℕ) := proportion (fun i => V (M*i+b)) N
def bits (L N : ℕ) := ℓ N/L

theorem progresion (hf : Pasa C U V) (hc : 1≤C)
    (hn : 1≤n) (hm : 0<m) (he : 2^(2*(C*plazo n m)) ≤ N)
    (hM : 0<M) (h1 : M≤2^n) (hb : b≤2^n) :
    ∃ X≥N, proportion U X ≤ mide V N M b+(1/2^(C*plazo n m)+2*K*Real.sqrt n/m) := by
  obtain ⟨j,w,hw,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hM.ne'
  have hj : j≤n :=
    le_of_not_gt fun e => ((Nat.pow_lt_pow_right (by decide : 1<2) e).trans_le
      ((Nat.le_mul_of_pos_right _ hw.pos).trans h1)).false
  have ha : Marco n 0 j b w := ⟨hn,by omega,hb,hw,
    (Nat.le_mul_of_pos_left w (by positivity : 0<2^j)).trans h1⟩
  have hv : ∀ i : ℕ, origen 0 j b w i=2^j*w*i+b := by intro i;unfold origen;ring
  refine ⟨cantidad (tipo 0 j b) w*N,Nat.le_mul_of_pos_left _ (Nat.mul_pos (by positivity) hw.pos),?_⟩
  simpa only [hv,mide] using ha.precio hf hc hm he

def Grande (C L : ℕ) (ρ : ℝ) :=
  1040*C≤L ∧ (2*K)^2*(16*C) ≤ L*ρ^2

theorem existe (C : ℕ) (he : 0<ρ) : ∃ L, Grande C L ρ := by
  obtain ⟨L,hL⟩ := exists_nat_gt ((2*K)^2*(16*C)/ρ^2)
  refine ⟨max (1040*C) L,le_max_left ..,?_⟩
  rw [←div_le_iff₀ (by positivity)]
  exact hL.le.trans (Nat.cast_le.mpr (le_max_right ..))

theorem maximo (hc : 1≤C) (hg : Grande C L ρ) :
    260*bits L N ≤ corte C N := by
  rw [corte,Nat.le_div_iff_mul_le (by omega : 0<4*C)]
  refine le_trans ?_ (Nat.mul_div_le (ℓ N) L)
  unfold bits
  linarith only [Nat.mul_le_mul_right (ℓ N/L) hg.1]

theorem chico (hc : 1≤C) (hg : Grande C L ρ) (he : 0<ρ) (hm : 0<resto C N) :
    2*K*Real.sqrt (bits L N)/resto C N ≤ ρ := by
  let m := resto C N
  let n := bits L N
  have hn : (L:ℝ)*n ≤ 16*C*(m:ℝ)^2 := by
    exact_mod_cast (Nat.mul_div_le (ℓ N) L).trans (largo_resto hc hm)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow ρ]
  apply le_of_mul_le_mul_left _ (show 0<(16:ℝ)*C by positivity)
  have hx := mul_le_mul_of_nonneg_right hg.2 (Nat.cast_nonneg (α:=ℝ) n)
  have hy := mul_le_mul_of_nonneg_left hn (sq_nonneg ρ)
  change (16:ℝ)*C*((2*K)^2*n) ≤ 16*C*(ρ^2*(m:ℝ)^2)
  linarith only [hx,hy]

end
#print axioms progresion
#print axioms existe
#print axioms maximo
#print axioms chico
end Longitud
