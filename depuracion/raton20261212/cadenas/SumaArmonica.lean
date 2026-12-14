/- Sumación parcial con denominadores desplazados. -/
import PrecioLocal
namespace Camaleonas.Huecos
open Finset
variable {n z w : ℕ} {f : ℕ → ℝ}

noncomputable def suma (z n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, f i/((z:ℝ)+i)
noncomputable def masa (z n : ℕ) := suma z n (fun _ => 1)

theorem suma_partir (z t k : ℕ) (f : ℕ → ℝ) :
    suma z (t+k) f=suma z t f+suma (z+t) k (fun i => f (t+i)) := by
  simp [suma,sum_range_add,add_assoc]

theorem parcial (hz : 0<z) (hf : ∀ t≤n, ∑ i ∈ range t, f i≤(z:ℝ)) :
    suma z n f ≤ 1+((∑ i ∈ range n, f i)-z)/((z:ℝ)+n) := by
  induction n with
  | zero =>
    have hv : (z:ℝ)≠0 := by positivity
    simp [suma,neg_div,div_self hv]
  | succ n ih =>
    have hw := ih (fun t ht => hf t (by omega))
    have hj : suma z (n+1) f=suma z n f+f n/((z:ℝ)+n) := by
      unfold suma; rw [sum_range_succ]
    have hb := hf (n+1) le_rfl
    rw [hj]
    refine (add_le_add_left hw _).trans ?_
    rw [add_assoc,←add_div,sub_add_eq_add_sub,←sum_range_succ]
    have hn : (0:ℝ)<(z:ℝ)+n := by positivity
    apply add_le_add_right
    rw [div_le_div_iff₀ hn (by positivity),Nat.cast_add,Nat.cast_one]
    nlinarith

theorem unidad (hz : 0<z) (hf : ∀ t≤n, ∑ i ∈ range t, f i≤(z:ℝ)) :
    suma z n f ≤ 1 := by
  have hs := parcial hz hf
  have hq := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf n le_rfl))
    (show (0:ℝ)≤(z:ℝ)+n by positivity)
  linarith

theorem masa_pos (z n : ℕ) : 0≤masa z n := by
  unfold masa suma
  apply sum_nonneg; intros; positivity

theorem coste_inicial (hz : 0<z) (n w : ℕ) :
    masa z n-masa (z+w) n ≤ (w:ℝ)/z := by
  have ha := suma_partir z w n (fun _ => 1)
  rw [add_comm w n,suma_partir z n w] at ha
  change masa z n+masa (z+n) w=masa z w+masa (z+w) n at ha
  have hw : masa z w≤(w:ℝ)/z := by
    unfold masa suma
    calc
      _ ≤ ∑ _i ∈ range w, (1:ℝ)/z := by
        apply sum_le_sum
        intro i _
        exact one_div_le_one_div_of_le (by positivity) (by simp)
      _ = _ := by simp [div_eq_mul_inv]
  linarith [masa_pos (z+n) w]

theorem mover (hz : 0<z) (hf : ∀ i, f i≤1) (n w : ℕ) :
    suma z n f ≤ suma (z+w) n f + (w:ℝ)/z := by
  have hs : suma z n f-suma (z+w) n f≤masa z n-masa (z+w) n := by
    unfold masa suma
    rw [←sum_sub_distrib,←sum_sub_distrib]
    apply sum_le_sum
    intro i _
    have hh : 0≤1/((z:ℝ)+i)-1/(((z+w:ℕ):ℝ)+i) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by simp))
    have := mul_le_of_le_one_left hh (hf i)
    rw [mul_sub,mul_one_div,mul_one_div] at this
    exact this
  exact sub_le_iff_le_add'.mp (hs.trans (coste_inicial hz n w))

#print axioms parcial
#print axioms unidad
#print axioms mover
end Camaleonas.Huecos
