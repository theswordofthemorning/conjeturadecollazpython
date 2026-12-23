import CodexBAlternancia

/- Codex B · Corregir el signo en cada generación del árbol binario.
   El promedio nulo en cada bloque de descendientes contradice un
   coste total finito cuando el valor absoluto es uno. -/
namespace CodexBGeneracionSigno
open CodexBAlternancia Auditoria Auditoria.Arbol Filter Topology Finset
open CodexBPliegue
noncomputable section
variable {f g : ℕ → ℝ} {x b k : ℕ}

def alternado (f : ℕ → ℝ) (n : ℕ) := (-1:ℝ)^(Nat.log 2 n)*f n

theorem nivel (h : 0<b) (l : b*2^k≤x) (u : x<(b+1)*2^k) :
    Nat.log 2 x=Nat.log 2 b+k := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ h.ne')).trans l
  rw [show Nat.log 2 b+k+1=Nat.log 2 b+1+k by omega,pow_add]
  exact u.trans_le (Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self (by decide : 1<2) b))

theorem bloque (f : ℕ → ℝ) (h : 0<b) (k : ℕ) :
    |media (alternado f) b k|=|media f b k| := by
  have t : b*2^k≤(b+1)*2^k := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have u : trozo (alternado f) (b*2^k) ((b+1)*2^k)=
      (-1:ℝ)^(Nat.log 2 b+k)*trozo f (b*2^k) ((b+1)*2^k) := by
    rw [trozo_suma _ t,trozo_suma _ t,mul_sum]
    exact sum_congr rfl fun i hi=>by
      rw [alternado,nivel h (mem_Ico.mp hi).1 (mem_Ico.mp hi).2]
  rw [media,media,u,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_div]

theorem arbol (h : Alterna f) (c : Cambios f) :
    CodexBPliegue.Arbol (alternado f) := by
  apply Casi.reunir (m:=2) (by decide)
  intro r l
  have d : Casi (fun n=>f (2*n+r)) (fun n=>f (2*n)) := by
    simpa only [add_zero] using CodexBFronteraProgresion.corre c (by decide : 0<2) r 0
  unfold Casi at *
  apply d.congr_atTop
  filter_upwards [eventually_ge_atTop 1] with n v
  have e := nivel (b:=n) (k:=1) (x:=2*n+r) v (by omega) (by omega)
  rw [show (2*n+r)/2=n by omega,h.1,alternado,alternado,e,pow_succ,
      show (-1:ℝ)^Nat.log 2 n*(-1)*f (2*n+r)-(-1:ℝ)^Nat.log 2 n*f n=
        -((-1:ℝ)^Nat.log 2 n)*(f (2*n+r)- -f n) by ring,
      abs_mul,abs_neg,abs_pow,abs_neg,abs_one,one_pow,one_mul]

theorem imposible (bin : ∀ n, 0<n → |g n|=1)
    (h : ∀ b, 0<b → Tendsto (media g b) atTop (𝓝 0)) :
    ¬Summable (coste g) := by
  intro hs
  have cap : CauchySeq (acum (coste g)) := hs.hasSum.tendsto_sum_nat.cauchySeq
  obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp cap (1/4) (by norm_num)
  let K := n+1
  have hk : (0:ℝ)<K := by exact_mod_cast (show 0<K by unfold K;omega)
  have cota (k : ℕ) : (∑ i ∈ range K, |media g (K+i) k-g (K+i)|) ≤
      (2*(K:ℝ))*(1/4) := by
    have ht : trozo (coste g) (K*2) (K*2^(k+1)) ≤ 1/4 := by
      have e := hn (K*2^(k+1)) (le_trans (Nat.le_succ n)
        (Nat.le_mul_of_pos_right _ (by positivity))) (K*2) (by unfold K;omega)
      rw [Real.dist_eq] at e
      exact (le_abs_self _).trans e.le
    have htotal := mul_le_mul_of_nonneg_left ht (by positivity : 0≤2*(K:ℝ))
    rw [←reparto,mul_sum] at htotal
    refine le_trans (sum_le_sum ?_) htotal
    intro i hi
    refine (a_raiz _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (carga_pos ..))
    have hei := mem_range.mp hi
    exact_mod_cast (show K+i+1≤2*K by omega)
  have li : Tendsto (fun k : ℕ => ∑ i ∈ range K, |media g (K+i) k-g (K+i)|)
      atTop (𝓝 (∑ i ∈ range K, |0-g (K+i)|)) := by
    apply tendsto_finsetSum
    intro i _
    exact ((h (K+i) (by unfold K;omega)).sub_const (g (K+i))).abs
  have q := le_of_tendsto' li cota
  have z (i : ℕ) : |0-g (K+i)|=1 := by
    rw [zero_sub,abs_neg,bin _ (by unfold K;omega)]
  simp only [z,sum_const,card_range,nsmul_eq_mul,mul_one] at q
  linarith

theorem infinitos (h : Alterna f) (u : ∀ n, |f n|≤1) (v : ∀ n, 0<n → |f n|=1) :
    ¬Cambios f := by
  intro c
  have t := cero h u c
  apply imposible (g:=alternado f) _ _ (arbol h c)
  · intro i p
    rw [alternado,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,v _ p]
  · intro b p
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have s := (limite (f:=f) t b p).abs
    rw [abs_zero] at s
    exact s.congr' (Eventually.of_forall fun i=>(bloque f p i).symm)

end
end CodexBGeneracionSigno
#print axioms CodexBGeneracionSigno.bloque
#print axioms CodexBGeneracionSigno.arbol
#print axioms CodexBGeneracionSigno.imposible
#print axioms CodexBGeneracionSigno.infinitos
