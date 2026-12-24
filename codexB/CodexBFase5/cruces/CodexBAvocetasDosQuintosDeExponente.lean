import CodexBAvocetasCuantosHuecosQuedanParaSiempre

/- Codex B · R855 · Avocetas. Comparación entera de las potencias. El margen estricto entre 33^5 y 4 por 25^5 absorbe cualquier constante fija. -/
namespace CodexBAvocetasDosQuintosDeExponente
variable {A B n K N d : ℕ}

theorem factor (h : B<A) (n : ℕ) : n*B^n≤B*A^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = n*B^n*B+B^n*B := by ring
      _ ≤ B*A^n*B+A^n*B := Nat.add_le_add (Nat.mul_le_mul_right _ ih)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.le n))
      _ = B*A^n*(B+1) := by ring
      _ ≤ B*A^n*A := Nat.mul_le_mul_left _ h
      _ = _ := by ring

theorem supera (h : B<A) (p : 0<B) (l : B*K<n) : K*B^n<A^n := by
  apply Nat.lt_of_mul_lt_mul_left (a:=B)
  rw [←mul_assoc]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right l (by positivity)) (factor h _)

theorem distingue (h : 33^d≤K*25^d*N) (l : (25^5*4)*K^5<d) : 4^d<N^5 := by
  by_contra! e
  have g := supera (by decide : 25^5*4<33^5) (by decide) l
  apply g.not_ge
  calc
    _ = (33^d)^5 := by rw [←pow_mul,←pow_mul,mul_comm 5 d]
    _ ≤ (K*25^d*N)^5 := Nat.pow_le_pow_left h 5
    _ = K^5*(25^5)^d*N^5 := by rw [mul_pow,mul_pow,←pow_mul,←pow_mul,mul_comm d 5]
    _ ≤ K^5*(25^5)^d*4^d := Nat.mul_le_mul_left _ e
    _ = _ := by rw [mul_assoc,←mul_pow]

end CodexBAvocetasDosQuintosDeExponente
#print axioms CodexBAvocetasDosQuintosDeExponente.factor
#print axioms CodexBAvocetasDosQuintosDeExponente.supera
#print axioms CodexBAvocetasDosQuintosDeExponente.distingue
