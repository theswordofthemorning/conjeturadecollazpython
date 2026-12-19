import TodaLaLista

/-! La probabilidad de conservar al menos dos estados crece a lo sumo
  linealmente con la longitud en bits del intervalo de traslaciones. -/
namespace Listas
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open scoped Classical
noncomputable section
variable {p q r : Pt} {x t : ℝ} {k n : ℕ}
variable {A : SetP} {N j : ℕ} {a : ℝ}
variable {m d : ℕ}

theorem en_cero (d : ℕ) (A : SetP) : mu d A 0 = if A.card ≤ d then 0 else 1 := by
  have he : walk 0 0 = id := rfl
  simp [mu,media,indica,he]

theorem mas_tiempo (d : ℕ) (A : SetP) : Antitone (mu d A) := by
  apply antitone_nat_of_succ_le
  intro k
  induction k generalizing A with
  | zero =>
    rw [en_cero]
    split
    · rename_i h
      have hh (b : ℕ) : mu d (push A b) 0=0 := by
        rw [en_cero,ite_eq_left ((push_card A b).trans h)]
      linarith only [paso d A 0,hh 0,hh 1]
    exact mu_le ..
  | succ k ih =>
    linarith only [paso d A (k+1),paso d A k,ih (push A 0),ih (push A 1)]

theorem mas_formas {U : SetP} (h : A ⊆ U) (d k : ℕ) : mu d A k ≤ mu d U k := by
  unfold mu media
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro i _
  have he := card_le_card (image_mono (walk k i) h)
  unfold indica
  split <;> split <;> first | norm_num; done | omega

theorem uno_solo (hm : 0<m) (hl : Altas N 0 A x) :
    mu 1 A (m^2) ≤ 0*pesada N A x+B*((2^21+1)*N)/m+(B*3/m)*mass A x := by
  rw [zero_mul,zero_add,div_mul_eq_mul_div,←add_div,le_div_iff₀ (by positivity),mul_comm]
  exact (suma_lineal hm hl).trans_eq (by ring)

theorem despues (hn : 1≤n) (hm : 0<m) :
    (m:ℝ)*mu 1 (abanico n) (256*n+m^2) ≤ 2^37*B*n := by
  have hb := Bpos
  have h := recorta (by norm_num : (0:ℝ)≤0)
    (by exact div_nonneg (mul_nonneg Bpos.le (by norm_num)) (Nat.cast_nonneg m) :
      0≤B*3/m) (fun h => uno_solo hm h) (entrada hn)
  have hu : (0.98:ℝ)^(256*n)*mass (abanico n) 0 ≤ (n:ℝ) :=
    (corta n).trans ((pow_le_one₀ (by norm_num) (by norm_num)).trans (by exact_mod_cast hn))
  rw [zero_mul,zero_add,div_mul_eq_mul_div,←add_div,le_div_iff₀ (by positivity),mul_comm] at h
  push_cast at h
  linarith only [h,mul_le_mul_of_nonneg_left hu hb.le,mul_nonneg hb.le
    (Nat.cast_nonneg (α:=ℝ) n)]

def L := 32+2^40*B

theorem Lgrande : 32 ≤ L := le_add_of_nonneg_right
  (mul_nonneg (by positivity) Bpos.le)

theorem superior_una (hn : 1≤n) (k : ℕ) :
    Real.sqrt k * mu 1 (abanico n) k ≤ L*n := by
  by_cases he : k<512*n
  · have h1 : (k:ℝ) < 512*n := by exact_mod_cast he
    have h2 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h3 : Real.sqrt k ≤ 32*n := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by nlinarith⟩
    exact (mul_le_of_le_one_right (by positivity) (mu_le ..)).trans
      (h3.trans (mul_le_mul_of_nonneg_right Lgrande (by positivity)))
  let m := Nat.sqrt (k-256*n)
  have hm : 0 < m := Nat.le_sqrt.mpr (by omega : 1*1 ≤ k-256*n)
  have hj : 256*n+m^2 ≤ k := by have := Nat.sqrt_le' (k-256*n); unfold m; omega
  have hu : k ≤ 8*m^2 := by
    have h : k-256*n < (m+1)^2 := Nat.lt_succ_sqrt' _
    have ht : k ≤ 2*(k-256*n) := by omega
    have hs := Nat.pow_le_pow_left (show m+1 ≤ 2*m by omega) 2
    nlinarith
  have hl : Real.sqrt k ≤ 3*m := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [show (k:ℝ) ≤ 8*(m:ℝ)^2 by exact_mod_cast hu]⟩
  refine (mul_le_mul hl (mas_tiempo _ _ hj) (mu_pos ..) (by positivity)).trans ?_
  unfold L
  linarith only [despues hn hm,Nat.cast_nonneg (α:=ℝ) n,
    mul_nonneg Bpos.le (Nat.cast_nonneg (α:=ℝ) n)]

end
#print axioms mas_tiempo
#print axioms mas_formas
#print axioms uno_solo
#print axioms despues
#print axioms superior_una
end Listas
