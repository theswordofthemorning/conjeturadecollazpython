import PromedioLocal

/-!
  Media exponencial exacta de cualquier función de las paridades de d
  pasos en bloques disjuntos. La cola sirve para errores pequeños y
  para una familia entera de sesgos en progresiones impares.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}

def lotes (d : ℕ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, x => f x + lotes d f n (iterar d x)

def inclina (f : ℕ → ℝ) (u : ℝ) (x : ℕ) := Real.exp (u*f x)

theorem Local.lotes (hf : Local d f) (n : ℕ) : Local (d*n) (Baile.lotes d f n) := by
  induction n with
  | zero => intro i x; rfl
  | succ n ih =>
    intro i x
    have hs := hf.alarga (show d≤d*(n+1) by rw [Nat.mul_succ]; omega)
    rw [Baile.lotes,Baile.lotes,hs,Nat.mul_succ,add_comm (d*n)]
    exact congrArg (f x + ·) (ih.lee d i x)

theorem Local.exp (hf : Local d f) (u : ℝ) : Local d (inclina f u) := by
  intro i x
  rw [inclina,inclina,hf]

theorem multiplicar (hf : Local d f) (n : ℕ) (u : ℝ) :
    mediaB (d*n) (inclina (lotes d f n) u) = (mediaB d (inclina f u))^n := by
  induction n with
  | zero => simp [mediaB,inclina,lotes]
  | succ n ih =>
    have h : inclina (lotes d f (n+1)) u =
        fun x => inclina f u x * inclina (lotes d f n) u (iterar d x) := by
      funext x
      rw [inclina,lotes,mul_add,Real.exp_add]
      rfl
    rw [h,Nat.mul_succ,add_comm (d*n),factor (hf.exp u) ((hf.lotes n).exp u),ih,pow_succ']

theorem cota_momento (hz : mediaB d f=0) (ha : ∀ i, |f i|≤1) (hu : |u|≤1) :
    mediaB d (inclina f u) ≤ Real.exp (u^2) := by
  have ht (i : ℕ) : inclina f u i ≤ u*f i+(u^2+1) := by
    have h : |u*f i| ≤ |u| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg u) (ha i)
    have hx := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (h.trans hu))
    have hy : (u*f i)^2 ≤ u^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    unfold inclina
    linarith only [hx,hy]
  unfold mediaB at hz ⊢
  have hp : (0:ℝ)<2^d := by positivity
  have he := (div_eq_zero_iff.mp hz).resolve_right hp.ne'
  apply le_trans _ (Real.add_one_le_exp _)
  rw [div_le_iff₀ hp]
  refine (sum_le_sum (s:=range (2^d)) (fun i _ => ht i)).trans ?_
  rw [sum_add_distrib,←mul_sum,he,sum_const,card_range,nsmul_eq_mul]
  push_cast
  apply le_of_eq
  ring

def peaje (d n : ℕ) (f : ℕ → ℝ) (u ε : ℝ) (x : ℕ) :=
  inclina (lotes d f n) u x * Real.exp (-(n:ℝ)*(u*ε))

theorem peaje_local (hf : Local d f) (n : ℕ) (u ε : ℝ) :
    Local (d*n) (peaje d n f u ε) := by
  intro i r
  rw [peaje,peaje,((hf.lotes n).exp u)]

theorem peaje_cota (hf : Local d f) (hz : mediaB d f=0) (ha : ∀ i, |f i|≤1)
    (hu : |u|≤1) (ε : ℝ) (n : ℕ) :
    mediaB (d*n) (peaje d n f u ε) ≤ Real.exp (u^2-u*ε)^n := by
  have he : mediaB (d*n) (peaje d n f u ε) =
      mediaB (d*n) (inclina (lotes d f n) u) * Real.exp (-(n:ℝ)*(u*ε)) := by
    simp only [mediaB,peaje,←sum_mul,div_mul_eq_mul_div]
  rw [he,multiplicar hf]
  have hp : 0≤mediaB d (inclina f u) :=
    div_nonneg (sum_nonneg (fun _ _ => (Real.exp_pos _).le)) (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hp (cota_momento hz ha hu) n) (Real.exp_pos _).le)
  rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_nat_mul]
  exact (congrArg Real.exp (by ring)).le

theorem peaje_uno (hn : n*ε≤lotes d f n x) (hu : 0≤u) :
    1≤peaje d n f u ε x := by
  rw [peaje,inclina,←Real.exp_add,Real.one_le_exp_iff]
  linarith only [mul_le_mul_of_nonneg_left hn hu]

#print axioms Local.lotes
#print axioms Local.exp
#print axioms multiplicar
#print axioms cota_momento
#print axioms peaje_local
#print axioms peaje_cota
#print axioms peaje_uno
end
end Baile
