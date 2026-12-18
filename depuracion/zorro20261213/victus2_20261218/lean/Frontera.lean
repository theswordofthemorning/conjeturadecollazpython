import Masas
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Un color binario de densidad estrictamente intermedia tiene
variación armónica infinita en el árbol binario con padre i / 2.
El índice i representa el b = i + 1 de COLA_LAZOS.md. -/
namespace Auditoria.Arbol
open Finset Filter Topology
open scoped Classical
noncomputable section

def acum (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, f i
def trozo (f : ℕ → ℝ) (a b : ℕ) := acum f b - acum f a
def media (f : ℕ → ℝ) (b k : ℕ) :=
  trozo f (b*2^k) ((b+1)*2^k) / 2^k
def coste (f : ℕ → ℝ) (i : ℕ) := |f i - f (i / 2)| / (i + (1:ℝ))
def carga (f : ℕ → ℝ) (b k : ℕ) :=
  ∑ j ∈ range k, trozo (coste f) (b*2^(j+1)) ((b+1)*2^(j+1))

variable {f : ℕ → ℝ} {p : ℝ}

lemma trozo_suma (g : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    trozo g a b = ∑ i ∈ Ico a b, g i := (sum_Ico_eq_sub g h).symm

lemma carga_pos (f : ℕ → ℝ) (b k : ℕ) : 0 ≤ carga f b k := by
  apply sum_nonneg
  intro j _
  rw [trozo_suma _ (Nat.mul_le_mul_right _ (Nat.le_succ _))]
  exact sum_nonneg fun _ _ => by unfold coste; positivity

lemma doble (f : ℕ → ℝ) (n : ℕ) :
    acum (fun i => f (i/2)) (n*2) = 2*acum f n := by
  unfold acum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    rw [show n*2/2 = n by omega,show (n*2+1)/2 = n by omega]
    ring

lemma diferencia (f : ℕ → ℝ) (b k : ℕ) :
    |media f b (k+1) - media f b k| ≤
    (b+1:ℝ) * trozo (coste f) (b*2^(k+1)) ((b+1)*2^(k+1)) := by
  let l := b*2^(k+1)
  let r := (b+1)*2^(k+1)
  have hl : l ≤ r := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h : media f b (k+1) - media f b k =
      (∑ i ∈ Ico l r, (f i-f (i/2))) / 2^(k+1) := by
    rw [sum_sub_distrib, ← trozo_suma f hl, ← trozo_suma (fun i => f (i / 2)) hl]
    unfold media trozo
    dsimp [l,r]
    simp only [pow_succ, ← Nat.mul_assoc, doble]
    field_simp
  rw [h, abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^(k+1))]
  rw [div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [trozo_suma _ hl, mul_sum, sum_mul]
  apply sum_le_sum
  intro i hi
  have he : (i:ℝ) + 1 ≤ (b+1:ℝ)*2^(k+1) := by
    exact_mod_cast (show i+1 ≤ (b+1)*2^(k+1) from (mem_Ico.mp hi).2)
  have e := mul_le_mul_of_nonneg_right he (by unfold coste; positivity : 0 ≤ coste f i)
  rw [show ((i:ℝ)+1)*coste f i = |f i-f (i/2)| from
       mul_div_cancel₀ _ (by positivity : (i:ℝ)+1 ≠ 0)] at e
  exact e.trans_eq (by ring)

lemma a_raiz (f : ℕ → ℝ) (b k : ℕ) :
    |media f b k - f b| ≤ (b+1:ℝ) * carga f b k := by
  induction k with
  | zero => simp [media,trozo,acum,sum_range_succ,carga]
  | succ k ih =>
    refine (abs_sub_le _ (media f b k) _).trans ?_
    rw [carga,sum_range_succ,mul_add, add_comm]
    exact add_le_add ih (diferencia f b k)

lemma reparto (f : ℕ → ℝ) (K k : ℕ) :
    ∑ i ∈ range K, carga f (K+i) k =
      trozo (coste f) (K*2) (K*2^(k+1)) := by
  unfold carga trozo
  rw [sum_comm]
  have e (j : ℕ) : (∑ i ∈ range K,
      (acum (coste f) ((K+i+1)*2^(j+1)) - acum (coste f) ((K+i)*2^(j+1)))) =
      acum (coste f) (K*2^(j+1+1)) - acum (coste f) (K*2^(j+1)) := by
    have z := sum_range_sub (fun i => acum (coste f) ((K+i)*2^(j+1))) K
    simp only [← Nat.add_assoc,Nat.add_zero] at z
    rw [z,show (K+K)*2^(j+1)=K*2^(j+1+1) by rw [pow_succ _ (j+1)]; ring]
  simp_rw [e]
  simpa only [zero_add,pow_one] using
    sum_range_sub (fun j => acum (coste f) (K*2^(j+1))) k

lemma escala (h : Tendsto (fun n : ℕ => acum f n / n) atTop (𝓝 p))
    (a : ℕ) (ha : 0 < a) :
    Tendsto (fun k : ℕ => acum f (a*2^k) / (2:ℝ)^k) atTop (𝓝 (p*a)) := by
  have t : Tendsto (fun k : ℕ => a*2^k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left _ ha)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  refine ((h.comp t).mul_const (a:ℝ)).congr' (Eventually.of_forall fun k => ?_)
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

lemma limite (h : Tendsto (fun n : ℕ => acum f n / n) atTop (𝓝 p))
    (b : ℕ) (hb : 0 < b) :
    Tendsto (media f b) atTop (𝓝 p) := by
  have e := (escala h (b+1) (by omega)).sub (escala h b hb)
  rw [show p*↑(b+1:ℕ)-p*(b:ℝ) = p by push_cast; ring] at e
  unfold media trozo
  simp_rw [sub_div]
  exact e

theorem variacion_infinita (bin : ∀ i, f i = 0 ∨ f i = 1)
    (hp : 0 < p) (hq : p < 1)
    (h : Tendsto (fun n : ℕ => acum f n / n) atTop (𝓝 p)) :
    ¬ Summable (coste f) := by
  intro hs
  let d := min p (1-p)
  have hd : 0 < d := lt_min hp (sub_pos.mpr hq)
  have cap : CauchySeq (acum (coste f)) := hs.hasSum.tendsto_sum_nat.cauchySeq
  obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp cap (d/4) (by positivity)
  let K := n+1
  have hk : (0:ℝ) < K := by exact_mod_cast (show 0 < K by dsimp [K]; omega)
  have cota (k : ℕ) : (∑ i ∈ range K, |media f (K+i) k - f (K+i)|) ≤
      (2*(K:ℝ))*(d/4) := by
    have ht : trozo (coste f) (K*2) (K*2^(k+1)) ≤ d/4 := by
      have e := hn (K*2^(k+1)) (le_trans (Nat.le_succ n)
        (Nat.le_mul_of_pos_right _ (by positivity))) (K*2) (by dsimp [K]; omega)
      rw [Real.dist_eq] at e
      exact (le_abs_self _).trans e.le
    have htotal := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*(K:ℝ))
    rw [← reparto, mul_sum] at htotal
    refine le_trans (sum_le_sum ?_) htotal
    intro i hi
    refine (a_raiz _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (carga_pos ..))
    have hei := mem_range.mp hi
    exact_mod_cast (show K+i+1 ≤ 2*K by omega)
  have li : Tendsto (fun k : ℕ => ∑ i ∈ range K, |media f (K+i) k - f (K+i)|)
      atTop (𝓝 (∑ i ∈ range K, |p - f (K+i)|)) := by
    apply tendsto_finsetSum
    intro i _
    exact ((limite h (K+i) (by dsimp [K]; omega)).sub_const (f (K+i))).abs
  have hf : K*d ≤ ∑ i ∈ range K, |p - f (K+i)| := by
    rw [show K*d = ∑ _i ∈ range K, d by simp]
    apply sum_le_sum
    intro i _
    rcases bin (K+i) with hi|hi
    · rw [hi,sub_zero,abs_of_pos hp]
      exact min_le_left _ _
    · rw [hi,abs_of_neg (sub_neg.mpr hq),neg_sub]
      exact min_le_right _ _
  have hx := hf.trans (le_of_tendsto' li cota)
  linarith only [hx,mul_pos hk hd]

#print axioms variacion_infinita
end
end Auditoria.Arbol
