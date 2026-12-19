import FrecuenciaBloques

/-!
  De bloques disjuntos a todas las ventanas. Se cuenta cada posición
  de inicio una sola vez, también cuando admite varias fases.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}

variable {P : ℕ → Prop}

theorem riel (hd : 0<d) (hi : i<d) (f : ℕ → ℝ) (k : ℕ) :
    (∑ r∈range (k-(d-1)) with r%d=i, f r) =
      ∑ j∈range ((k-i)/d), f (i+d*j) := by
  symm
  apply sum_bij (fun j _ => i+d*j)
  · intro j hj
    have h := (Nat.lt_div_iff_mul_lt hd).mp (mem_range.mp hj)
    rw [Nat.mul_comm j] at h
    rw [mem_filter,mem_range,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
    exact ⟨by omega,rfl⟩
  · intro j _ l _ h
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
  · intro r hr
    obtain ⟨hk,he⟩ := mem_filter.mp hr
    have := mem_range.mp hk
    have ht := Nat.mod_add_div r d
    rw [he] at ht
    refine ⟨r/d,mem_range.mpr ((Nat.lt_div_iff_mul_lt hd).mpr ?_),ht⟩
    rw [Nat.mul_comm]
    omega
  intro j _
  rfl

theorem todos (hd : 0<d) (f : ℕ → ℝ) (k : ℕ) :
    (∑ r∈range (k-(d-1)),f r) =
      ∑ i∈range d, ∑ j∈range ((k-i)/d), f (i+d*j) := by
  rw [←sum_fiberwise_of_maps_to (t:=range d) (g:=fun x => x%d)
    (fun i _ => mem_range.mpr (Nat.mod_lt i hd))]
  exact sum_congr rfl (fun i hi => riel hd (mem_range.mp hi) f k)

theorem suma_lotes (hd : 0<d) (f : ℕ → ℝ) (k x : ℕ) :
    (∑ r∈range (k-(d-1)),f (iterar r x)) =
      ∑ i∈range d, lotes d f ((k-i)/d) (iterar (min k i) x) := by
  rw [todos hd]
  apply sum_congr rfl
  intro i _
  rw [suma]
  by_cases h : i≤k
  · simp only [min_eq_right h,tirada]
  simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]

theorem conjunta (hd : 0<d) (h : equilibrada P d ε k x) :
    |(#(puntos P (k-(d-1)) x):ℝ)-↑(k-(d-1)) * tasa P d| < ↑(k-(d-1))*ε := by
  have hex : (↑(k-(d-1)):ℝ) = ∑ i∈range d, (((k-i)/d:ℕ):ℝ) := by
    simpa using todos hd (fun _ => (1:ℝ)) k
  have he : (#(puntos P (k-(d-1)) x):ℝ)-↑(k-(d-1))*tasa P d =
      ∑ r∈range (k-(d-1)),desvio P d (iterar r x) := by
    unfold puntos desvio marca
    rw [sum_sub_distrib,sum_boole,sum_const,card_range,nsmul_eq_mul]
  rw [he,suma_lotes hd,hex,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans_lt ?_
  exact sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hd.ne') (fun i hi => h i (mem_range.mp hi))

theorem parcial (hd : 6≤d) (he : 0<ε) (h : equilibrada (copia d) d ε k x) :
    (#(puntos (copia d) (k-(d-1)) x):ℝ) < k*(15/2^d+ε) := by
  have h1 := (abs_lt.mp (conjunta (by omega) h)).2
  rw [exacta hd] at h1
  have ht : (↑(k-(d-1)):ℝ) ≤ k := by exact_mod_cast Nat.sub_le ..
  exact lt_of_lt_of_le (by linarith only [h1] :
    (#(puntos (copia d) (k-(d-1)) x):ℝ)<↑(k-(d-1))*(15/2^d+ε))
    (mul_le_mul_of_nonneg_right ht (by positivity))

#print axioms riel
#print axioms todos
#print axioms suma_lotes
#print axioms conjunta
#print axioms parcial
end
end Baile
