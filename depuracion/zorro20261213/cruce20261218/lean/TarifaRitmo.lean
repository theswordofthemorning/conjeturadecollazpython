import PerfilRitmo

/-!
  La fecha fija no paga todos los pesos. Se cobra el intervalo de pesos
  que aún cumple la banda simétrica. Adaptación de Paths/Pin.lean de
  R. Banthia (Apache 2.0) con la otra pendiente.
-/
namespace Ritmo
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power CollatzLocal.Curve
open scoped Classical
variable {h H z t k : ℕ} {S : Finset ℕ} {D : ℝ}

theorem tramo {g : ℝ} (hg : 0 < g) (hu : g ≤ 1) (hz : 10000 ≤ z)
    (h : ∀ x ∈ S, g * x ≤ z ∧ (z : ℝ) ≤ g * x + 5000) :
    harm S ≤ 10002 / z := by
  rcases S.eq_empty_or_nonempty with e|ne
  · rw [e,harm,sum_empty]
    positivity
  let a := S.min' ne
  let b := S.max' ne
  have hb : b ∈ S := max'_mem _ _
  have ha : a ∈ S := min'_mem _ _
  have c : (S.card:ℝ) + a ≤ b + 1 := by
    have h1 : S ⊆ Icc a b := fun _ hx => mem_Icc.mpr ⟨min'_le _ _ hx,le_max' _ _ hx⟩
    have h2 := card_le_card h1
    rw [Nat.card_Icc] at h2
    have h3 : a ≤ b := min'_le _ _ hb
    exact_mod_cast (show S.card + a ≤ b + 1 by omega)
  have ancho : (S.card:ℝ)*g ≤ 5001 := by
    linarith only [mul_le_mul_of_nonneg_right c hg.le,(h a ha).2,(h b hb).1,hu]
  have grande : (10000:ℝ) ≤ z := by exact_mod_cast hz
  have margen : 0 < (z:ℝ) - 5000 := by linarith
  calc
    _ ≤ ∑ _ ∈ S, g / (z-5000:ℝ) := by
      refine sum_le_sum fun x hx => ?_
      have hxg : (z:ℝ)-5000 ≤ g*x := by linarith only [(h x hx).2]
      have hp : 0 < (x:ℝ) := pos_of_mul_pos_right (margen.trans_le hxg) hg.le
      rwa [div_le_div_iff₀ hp margen,one_mul]
    _ = (S.card:ℝ)*g / (z-5000:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_div_assoc]
    _ ≤ 5001 / (z-5000:ℝ) := div_le_div_of_nonneg_right ancho margen.le
    _ ≤ _ := by
      rw [div_le_div_iff₀ margen (by linarith)]
      linarith

theorem cantidad (hd : 0 ≤ D) (h : ∀ k ∈ S, |2*(k:ℝ)-t| ≤ D) :
    (S.card:ℝ) ≤ D+1 := by
  rcases S.eq_empty_or_nonempty with e|ne
  · simp [e]; linarith
  let a := S.min' ne
  let b := S.max' ne
  have hb : b ∈ S := max'_mem _ _
  have ha : a ∈ S := min'_mem _ _
  have c : (S.card:ℝ) + a ≤ b + 1 := by
    have h1 : S ⊆ Icc a b := fun _ hx => mem_Icc.mpr ⟨min'_le _ _ hx,le_max' _ _ hx⟩
    have h2 := card_le_card h1
    rw [Nat.card_Icc] at h2
    have h3 : a ≤ b := min'_le _ _ hb
    exact_mod_cast (show S.card + a ≤ b + 1 by omega)
  linarith only [c,abs_le.mp (h a ha),abs_le.mp (h b hb)]

def Testigo (H : ℕ) (D : ℝ) (x z : ℕ) :=
  x < 2^H ∧ ∃ t, Recordar x t ∧ advance x t=z ∧ |2*(oddCount x t:ℝ)-t| ≤ D

theorem receptor (hz : 10000 ≤ z) (hd : 0 ≤ D) (h : ∀ x ∈ S, Testigo H D x z) :
    harm S ≤ (14900*(H:ℝ)+1)*(D+1)*(10002/z) := by
  have h' : ∀ x ∈ S, ∃ t, Recordar x t ∧ advance x t=z ∧ |2*(oddCount x t:ℝ)-t| ≤ D :=
    fun x hx => (h x hx).2
  choose! hora ht he hc using h'
  let U := range (14900*H+1)
  rw [mul_assoc,show (14900:ℝ)*H+1 = (U.card:ℝ) by simp [U]]
  refine harm_total hora ?_ ?_
  · intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (hasta (h x hx).1
      (by rw [he x hx]; omega) (ht x hx)))
  intro i _
  let V := S.filter fun x => hora x = i
  let W := V.image fun x => oddCount x i
  have hw : (W.card:ℝ) ≤ D+1 := by
    refine cantidad (t:=i) hd ?_
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    obtain ⟨ha,hh⟩ := mem_filter.mp hx
    rw [←hh]
    exact hc x ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (by positivity))
  refine harm_total (fun x => oddCount x i) (fun x hx => mem_image_of_mem _ hx) ?_
  intro k hk
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
  obtain ⟨am,ah⟩ := mem_filter.mp ha
  refine tramo (gain_pos a i) (by rw [←ah]; exact suave (ht a am)) hz ?_
  intro x hx
  obtain ⟨xm,xw⟩ := mem_filter.mp hx
  obtain ⟨xs,xe⟩ := mem_filter.mp xm
  have e : gain a i = gain x i := by rw [gain,gain,xw]
  rw [e,←xe,←he x xs]
  exact ⟨gain_le x _,redondeo (ht x xs)⟩

theorem cobro {u : ℝ} {P : ℕ → Prop} (hd : 0 ≤ D)
    (hp : ∀ V : Finset ℕ, (∀ z ∈ V, P z) → harm V ≤ u)
    (h : ∀ x ∈ S, ∃ z, 10000 ≤ z ∧ P z ∧ Testigo H D x z) :
    harm S ≤ (14900*(H:ℝ)+1)*(D+1)*10002*u := by
  choose! f hf ha ht using h
  let V := S.image f
  have hv (x : ℕ) (hx : x ∈ S) : f x ∈ V := mem_image_of_mem _ hx
  have he (z : ℕ) (hz : z ∈ V) : 10000 ≤ z ∧ P z := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact ⟨hf _ hx,ha _ hx⟩
  rw [harm_groups _ hv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp V fun z hz => (he z hz).2)
    (by positivity))
  rw [harm,mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [mul_assoc _ 10002,mul_one_div]
  refine receptor (he z hz).1 hd ?_
  intro x hx
  obtain ⟨hx,e⟩ := mem_filter.mp hx
  rw [←e]
  exact ht x hx

#print axioms tramo
#print axioms cantidad
#print axioms receptor
#print axioms cobro
end Ritmo
