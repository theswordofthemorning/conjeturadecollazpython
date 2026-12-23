import CodexBEscalasProximas

/- Codex B · La aproximación de 2 por cocientes de productos de 3 y 4
   sigue valiendo si todos los exponentes han de ser múltiplos de m. -/
namespace CodexBEscalasPeriodo
open CodexBEscalasProximas Filter Topology
variable {k m : ℕ}

theorem estrecha (p : 0<k) (l : 0<m) :
    ∃ u v, Escala u ∧ Escala v ∧ 0<v ∧ v^m<u^m ∧ k*u^m<(k+1)*v^m := by
  have t := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add 1
  rw [add_zero] at t
  have g := t.pow m
  rw [one_pow] at g
  have r : 1<((k:ℝ)+1)/k := (one_lt_div (by positivity)).mpr (by linarith)
  obtain ⟨j,q,d⟩ := ((eventually_gt_atTop 0).and (g.eventually_lt_const r)).exists
  obtain ⟨u,v,a,b,w,e,z⟩ := cercanos j q
  have c : (j:ℝ)*u<(j+1:ℝ)*v := by exact_mod_cast z
  have h : (u:ℝ)/v < 1+1/(j:ℝ) := by
    field_simp
    linarith
  have f := (pow_le_pow_left₀ (by positivity) h.le m).trans_lt d
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity),mul_comm _ (k:ℝ)] at f
  exact ⟨u,v,a,b,w,Nat.pow_lt_pow_left e l.ne',by exact_mod_cast f⟩

theorem aproxima (p : 0<k) (l : 0<m) :
    ∃ a b, Escala a ∧ Escala b ∧ 0<b ∧ 2*b^m≤a^m ∧ k*a^m≤(k+1)*(2*b^m) := by
  obtain ⟨u,v,s,t,h,x,y⟩ := estrecha p l
  have g : 1<((u^m:ℕ):ℝ)/(v^m:ℕ) := by
    exact (one_lt_div (by positivity)).mpr (by exact_mod_cast x)
  obtain ⟨n,e,r⟩ := exists_nat_pow_near (by norm_num : (1:ℝ)≤2) g
  have j : (u^m)^n≤2*(v^m)^n := by
    rw [div_pow,div_le_iff₀ (by positivity)] at e
    exact_mod_cast e
  have z : 2*(v^m)^(n+1)<(u^m)^(n+1) := by
    rw [div_pow,lt_div_iff₀ (by positivity)] at r
    exact_mod_cast r
  refine ⟨_,_,potencia s (n+1),potencia t (n+1),by positivity,?_⟩
  rw [←pow_mul,←pow_mul,Nat.mul_comm (n+1),pow_mul,pow_mul]
  refine ⟨z.le,?_⟩
  rw [pow_succ _ n,pow_succ _ n]
  calc
    _ = (u^m)^n*(k*u^m) := by ring
    _ ≤ (2*(v^m)^n)*((k+1)*v^m) := Nat.mul_le_mul j y.le
    _ = _ := by ring

end CodexBEscalasPeriodo
#print axioms CodexBEscalasPeriodo.estrecha
#print axioms CodexBEscalasPeriodo.aproxima
