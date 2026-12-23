import CodexBMismaParteAlta

/- Codex B · De los restos a los enteros. En un intervalo diádico se
   paga como máximo el doble de la fracción de restos descartados. -/
namespace CodexBCasillasMitad
open Finset Filter CodexBBandaPeso CodexBExcepcionesMitad
noncomputable section
variable {n h j : ℕ} {f : ℕ → ℝ}

def tramo (h : ℕ) := Ico (2^h) (2^(h+1))
def agrupa (f : ℕ → ℝ) (h : ℕ) := ∑ x ∈ tramo h, f x
def nivel (x : ℕ) := 45*Nat.log 2 (Nat.log 2 x)
def Falta (x : ℕ) := x%2^D (nivel x) ∈ malas (nivel x)
instance (x : ℕ) : Decidable (Falta x) := by unfold Falta;infer_instance
def carga (x : ℕ) : ℝ := if Falta x then 1/((x:ℝ)+1) else 0

theorem positivo (x : ℕ) : 0≤carga x := by unfold carga;split <;> positivity

theorem pos (l : ∀ x, 0≤f x) (x : ℕ) : 0≤agrupa f x := sum_nonneg (fun i _=>l i)

theorem por_tramos (l : ∀ x, 0≤f x) (s : Summable (agrupa f)) : Summable f := by
  have e (N : ℕ) : ∑ x ∈ range (2^N), f x = f 0+∑ h ∈ range N, agrupa f h := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [←sum_range_add_sum_Ico f (Nat.pow_le_pow_right (by decide : 0<2)
        (Nat.le_succ N)),ih,sum_range_succ,add_assoc]
      rfl
  apply summable_of_sum_range_le l (c:=f 0+∑' j, agrupa f j)
  intro N
  have t : ∑ x ∈ range N, f x ≤ ∑ x ∈ range (2^N), f x :=
    sum_le_sum_of_subset_of_nonneg (range_mono Nat.lt_two_pow_self.le) (fun i _ _=>l i)
  rw [e] at t
  exact t.trans (add_le_add_right (s.sum_le_tsum _ (fun i _=>pos l i)) _)

theorem cuenta (v : D n≤h) (t : ∀ x ∈ tramo h, nivel x=n) :
    #((tramo h).filter Falta) ≤ #(malas n)*2^(h+1-D n) := by
  let p := (malas n) ×ˢ (range (2^(h+1-D n)))
  have e : (tramo h).filter Falta ⊆ p.image (fun z=>z.1+2^D n*z.2) := by
    intro x l
    obtain ⟨u,a⟩ := mem_filter.mp l
    unfold Falta at a
    rw [t x u] at a
    refine mem_image.mpr ⟨(x%2^D n,x/2^D n),mem_product.mpr ⟨a,mem_range.mpr ?_⟩,
      Nat.mod_add_div x (2^D n)⟩
    change x/2^D n<2^(h+1-D n)
    rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_add,Nat.sub_add_cancel (by omega)]
    exact (mem_Ico.mp u).2
  exact (card_le_card e).trans (card_image_le.trans_eq (by simp [p]))

theorem dias (v : D n≤h) (t : ∀ x ∈ tramo h, nivel x=n) :
    agrupa carga h ≤ 224012*(63/64:ℝ)^n := by
  let s := (tramo h).filter Falta
  have a : agrupa carga h ≤ (#s:ℝ)/(2:ℝ)^h := by
    unfold agrupa carga
    rw [←sum_filter]
    refine (sum_le_card_nsmul _ _ (1/(2:ℝ)^h) ?_).trans_eq ?_
    · intro i p
      have e := (mem_Ico.mp (mem_filter.mp p).1).1
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact (show (2:ℝ)^h ≤ (i:ℝ) by exact_mod_cast e).trans (by linarith)
    · rw [nsmul_eq_mul,←mul_div_assoc,mul_one]
  apply a.trans
  have e : 64^n*#s≤224012*63^n*2^h := calc
    _ ≤ 64^n*(#(malas n)*2^(h+1-D n)) := Nat.mul_le_mul_left _ (cuenta v t)
    _ ≤ (112006*63^n*2^D n)*2^(h+1-D n) := by
      rw [←mul_assoc];exact Nat.mul_le_mul_right _ (cota n)
    _ = _ := by
      rw [mul_assoc,←pow_add,Nat.add_sub_of_le (by omega : D n≤h+1),pow_succ];ring
  rw [div_pow,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (64^n:ℝ)]
  exact_mod_cast e

end
end CodexBCasillasMitad
#print axioms CodexBCasillasMitad.por_tramos
#print axioms CodexBCasillasMitad.dias
