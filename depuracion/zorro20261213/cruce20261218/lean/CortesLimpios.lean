import TarifaRitmo

/-!
  Precio de que falle alguna ventana. Para la segunda condición se
  conserva el control de la primera hasta el punto que causa el fallo.
-/
namespace Ritmo
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power CollatzLocal.Curve
open scoped Classical
variable {h H m b x : ℕ} {S : Finset ℕ}

theorem fuera (hb : 0<b)
    (hs : ∀ x ∈ S, 0<x ∧ rango x = b ∧ ¬ Fine h 0 b x) :
    harm S ≤ 1/(2:ℝ)^(16*h) := by
  let U := S.image fun x => x-2^b
  have hu : ∀ y ∈ U, y < 2^b ∧ ¬ Fine h 0 b y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hp,he,hf⟩ := hs x hx
    obtain ⟨hl,hr⟩ := rank_bounds hp he
    rw [pow_succ] at hr
    refine ⟨by omega,fun H => hf ?_⟩
    intro i hi
    have ho := count_period (x-2^b) b i hi
    rw [Nat.sub_add_cancel hl] at ho
    rw [offset,ho]
    exact H _ hi
  have eq : U.card = S.card := by
    refine card_image_iff.mpr ?_
    intro x hx y hy e
    have := (rank_bounds (hs x hx).1 (hs x hx).2.1).1
    have := (rank_bounds (hs y hy).1 (hs y hy).2.1).1
    dsimp at e
    omega
  have hw := deviation_count hb hu
  rw [eq,budget,zero_add,one_pow,mul_one,←pow_mul,Nat.mul_comm h] at hw
  calc
    _ ≤ ∑ _x ∈ S, 1/(2:ℝ)^b := by
      refine sum_le_sum fun x hx => one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast (rank_bounds (hs x hx).1 (hs x hx).2.1).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast hw

theorem ventanas (hs : ∀ x ∈ S,
    10000 ≤ x ∧ rango x ≤ H+13 ∧ ¬ Fine h 0 (rango x) x) :
    harm S ≤ ((H:ℝ)+14)*(1/(2:ℝ)^(16*h)) := by
  let U := range (H+14)
  rw [show (H:ℝ)+14 = (U.card:ℝ) by simp [U]]
  refine harm_total rango (fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hs x hx).2.1)) ?_
  intro b _
  by_cases hp : 0<b
  · refine fuera hp ?_
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨h1,_,h3⟩ := hs x hx
    rw [he] at h3
    exact ⟨by omega,he,h3⟩
  have eq : S.filter (fun x => rango x = b) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have := (hs x hx).1
    have hn : 1 ≤ rango x := Nat.le_log_of_pow_le (by decide) (by omega : 2^1≤x)
    omega
  rw [eq,harm,sum_empty]
  positivity

theorem sucios (hs : ∀ x ∈ S, x < 2^H ∧ ¬Limpio h x) :
    harm S ≤ (14900*(H:ℝ)+1)*(14900*(H:ℝ)+1)*10002*
      (((H:ℝ)+14)*(1/(2:ℝ)^(16*h))) := by
  refine cobro (by positivity) (fun _ h => ventanas h) ?_
  intro x hx
  obtain ⟨hh,hf⟩ := hs x hx
  unfold Limpio at hf
  push Not at hf
  obtain ⟨t,ht,hz,he⟩ := hf
  have hr : rango (advance x t) ≤ H+13 := by
    have hi := proyeccion ht
    have hm := Nat.pow_log_le_self 2 (show advance x t ≠ 0 by omega)
    have h0 : 0 < 2^H := by positivity
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    rw [pow_add]
    change 2^rango (advance x t) ≤ advance x t at hm
    omega
  refine ⟨_,hz,⟨hz,hr,he⟩,hh,t,ht,rfl,?_⟩
  have ha : (oddCount x t:ℝ) ≤ t := by exact_mod_cast count_le x t
  have hb : (t:ℝ) ≤ 14900*H := by exact_mod_cast hasta hh (by omega) ht
  apply abs_le.mpr
  constructor <;> linarith only [ha,hb,Nat.cast_nonneg (α:=ℝ) (oddCount x t)]

theorem limite_pos (h H : ℕ) : 0 ≤ limite h H := by
  have := radio_pos h H
  unfold limite
  positivity

theorem limite_mono {i j : ℕ} (hi : i ≤ h) (hj : j ≤ H) :
    limite i j ≤ limite h H := by
  unfold limite radio
  gcongr

theorem turbios (hm : 14 ≤ m) (hs : ∀ x ∈ S, x < 2^H ∧ Limpio h x ∧ ¬Despejado m x) :
    harm S ≤ (14900*(H:ℝ)+1)*(limite h H+1)*10002*(tasa^m/(1-tasa)) := by
  refine cobro (limite_pos h H) (fun _ ht => precio ht) ?_
  intro x hx
  obtain ⟨hu,hf,hg⟩ := hs x hx
  unfold Despejado at hg
  push Not at hg
  obtain ⟨t,ht,hz,he⟩ := hg
  have hl : 15000 ≤ advance x t :=
    le_trans (by decide : 15000 ≤ 2^14) ((Nat.pow_le_pow_right (by decide) hm).trans hz)
  have hp : x ≠ 0 := by have := proyeccion ht; omega
  refine ⟨advance x t,by omega,⟨hz,he⟩,hu,t,ht,rfl,?_⟩
  exact ((perfil hf ht hl t le_rfl).2).trans
    (limite_mono le_rfl (Nat.log_lt_of_lt_pow hp hu).le)

#print axioms fuera
#print axioms ventanas
#print axioms sucios
#print axioms limite_mono
#print axioms turbios
end Ritmo
