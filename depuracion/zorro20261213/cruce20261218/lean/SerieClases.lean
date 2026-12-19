import Cola

/-!
  La ley completa es la suma incondicional de los pesos puntuales.
  No queda una parte difusa que se pierda al pasar de sumas finitas.
-/
namespace Raices
open Finset Filter Topology CollatzLocal Auditoria IgualdadIdentitaria
open scoped Classical

noncomputable def parte (F : ℕ → Prop) (m : ℕ) : ℝ :=
  if F m then atomo m else 0

theorem suma_parte (F : ℕ → Prop) (S : Finset ℕ) :
    ∑ m ∈ S, parte F m = ley (fun m => F m ∧ m ∈ S) := by
  unfold parte
  rw [←sum_filter,←finita]
  exact misma fun _ _ => by rw [mem_filter,and_comm]

theorem serie (F : ℕ → Prop) : HasSum (parte F) (ley F) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/(ley F-a)) (by norm_num : (1:ℝ)<2)
    have e : 1/(2:ℝ)^k < ley F-a := by
      rw [div_lt_iff₀ (by positivity),mul_comm]
      exact (div_lt_iff₀ (sub_pos.mpr ha)).mp hk
    have b := (error_corte F (le_refl (altura k))).2.trans_lt e
    filter_upwards [eventually_ge_atTop (range (altura k))] with S hs
    rw [suma_parte]
    refine lt_of_lt_of_le ?_ (mon (F:=fun m => F m ∧ m < altura k)
      fun _ _ u => ⟨u.1,hs (mem_range.mpr u.2)⟩)
    linarith
  · intro a ha
    refine Eventually.of_forall fun S => ?_
    rw [suma_parte]
    exact (mon fun _ _ u => u.1).trans_lt ha

theorem suma_total : HasSum atomo 1 := by
  have h : parte (fun _ => True) = atomo := by ext; simp [parte]
  have a := serie (fun _ => True)
  rwa [h,plena (fun _ _ => trivial)] at a

theorem descomponer (F : ℕ → Prop) : ∑' m, parte F m = ley F :=
  (serie F).tsum_eq

theorem por_fila (r : ℕ) : ∑' m, parte (fun i => i%MF=r) m = carga r :=
  descomponer _

#print axioms serie
#print axioms suma_total
#print axioms descomponer
#print axioms por_fila
end Raices
