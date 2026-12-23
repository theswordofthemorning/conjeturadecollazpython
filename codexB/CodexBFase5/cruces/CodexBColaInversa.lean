import CodexBMargenes

/- Codex B · En cada periodo de tritos el coste de la inversión
   excede el presupuesto en a lo sumo una parte en 4^n. -/
namespace CodexBColaInversa
open Finset CodexBInversas CodexBMomentoSiete CodexBReparte CodexBMargenes
variable {n w s y : ℕ}

def indices (n w : ℕ) :=
  (range (3^w)).filter (fun i=>22244*n<coste (1597*n) i)

def caros (n w : ℕ) :=
  ((indices n w).image (fun i=>3*i+2)) ∪ ((indices n w).image (fun i=>(3*i+2)/2))

theorem levanta (l : 7*s≤w) :
    ∑ i ∈ range (3^w), base^(coste s i) ≤ (3:ℝ)^w*(23/15)^s := by
  let u := 3^(w-7*s)
  have e : 3^w=periodo s*u := by
    unfold u periodo
    rw [←pow_add,Nat.add_sub_of_le l]
  have z : (3:ℝ)^w=(periodo s:ℝ)*u := by exact_mod_cast e
  rw [e,columnas,z]
  simp_rw [alza]
  rw [sum_comm]
  simp only [sum_const,card_range,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (total s) (by positivity : 0≤(u:ℝ))).trans_eq (by ring)

theorem cantidad (l : 7*(1597*n)≤w) : 4^n*#(indices n w) ≤ 3^w := by
  have b : 1≤base := by unfold base;norm_num
  have h : (#(indices n w):ℝ)*base^(22244*n) ≤ (3:ℝ)^w*(23/15)^(1597*n) := by
    apply le_trans _ (levanta l)
    calc
      _ = ∑ _i ∈ indices n w, base^(22244*n) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ indices n w, base^(coste (1597*n) i) := by
        exact sum_le_sum fun i g=>pow_le_pow_right₀ b (mem_filter.mp g).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _=>by unfold base;positivity)
  have u := (mul_le_mul_of_nonneg_left (reserva n)
    (Nat.cast_nonneg (α:=ℝ) #(indices n w))).trans h
  rw [←mul_assoc,mul_comm _ (4^n:ℝ)] at u
  have z := le_of_mul_le_mul_right u (by positivity : 0<(23/15:ℝ)^(1597*n))
  exact_mod_cast z

theorem pocos (l : 7*(1597*n)≤w) : 4^n*#(caros n w) ≤ 2*3^w := by
  have t : #(caros n w)≤#(indices n w)+#(indices n w) :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have h := Nat.mul_le_mul_left (4^n) t
  rw [mul_add] at h
  have := cantidad l
  omega

theorem rapido (v : y%3≠0) (e : y<3^w) (h : y∉caros n w) :
    ∃ i j, j≤1 ∧ 3*i+2=2^j*y ∧ coste (1597*n) i≤22244*n := by
  by_cases l : y%3=2
  · have t : 3*(y/3)+2=y := by omega
    refine ⟨y/3,0,by decide,by simpa using t,?_⟩
    by_contra! a
    exact h (mem_union.mpr (Or.inl (mem_image.mpr
      ⟨y/3,mem_filter.mpr ⟨mem_range.mpr (by omega),a⟩,t⟩)))
  have t : 3*(2*y/3)+2=2*y := by omega
  refine ⟨2*y/3,1,le_rfl,by simpa using t,?_⟩
  by_contra! a
  exact h (mem_union.mpr (Or.inr (mem_image.mpr
    ⟨2*y/3,mem_filter.mpr ⟨mem_range.mpr (by omega),a⟩,by omega⟩)))

end CodexBColaInversa
#print axioms CodexBColaInversa.cantidad
#print axioms CodexBColaInversa.pocos
#print axioms CodexBColaInversa.rapido
