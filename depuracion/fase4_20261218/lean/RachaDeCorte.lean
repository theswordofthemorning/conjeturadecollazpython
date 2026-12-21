import SegundoCero

namespace TramoFinal
variable {u v w : Pal} {q t d : ℕ}

theorem cuota (h : (3:ℕ)^t ≤ 2^t*3^q) : 4*t ≤ 11*q := by
  have r := Nat.pow_le_pow_left h 4
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm t,Nat.mul_comm q] at r
  by_contra! c
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le c.le
  have hp : 0 < e := by omega
  have g : 2^(11*q)*3^(4*q) ≤ (3:ℕ)^(11*q) := by
    rw [pow_mul,pow_mul,pow_mul,←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have f := Nat.pow_lt_pow_left (by decide : 2<3) hp.ne'
  rw [he,pow_add,pow_add,mul_right_comm] at r
  exact (Nat.not_lt_of_ge r) (Nat.mul_lt_mul_of_le_of_lt g f (by positivity))

theorem pocos_ceros (hl : u.length = v.length)
    (hi : 3^unos u ≤ aporte u)
    (he : aporte u ≤ aporte v) : 4*ceros v ≤ 11*ceros u := by
  have h₁ : 3^unos u < 2^ceros v * 3^unos v :=
    lt_of_le_of_lt (hi.trans he) (lt_of_lt_of_le
      (Nat.lt_add_of_pos_right (by positivity)) (cota v))
  have h₂ : unos u + ceros u = unos v + ceros v := by rw [largo,hl,largo]
  have h := Nat.mul_lt_mul_of_pos_right h₁ (by positivity : 0<3^ceros u)
  rw [←pow_add,h₂,pow_add,mul_comm (2^ceros v),mul_assoc] at h
  exact cuota (Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left h))

theorem primer_tramo (v : Pal) {n : ℕ} (h : n ≤ v.length) :
    ∃ a b : Pal, v = a ++ b ∧ a.length = n := by
  refine ⟨v.take n,v.drop n,?_,?_⟩
  · exact (List.take_append_drop _ _).symm
  · rw [List.length_take,Nat.min_eq_left h]


theorem corte_interno (v : Pal) : ∃ e t : Pal,
    v = e++t ∧ aporte t < 3^unos t ∧
    aporte v ≤ 3^unos t * 2^unos e * 3^ceros e ∧
    3^unos v ≤ 3^unos t * 2^unos e * 3^ceros e := by
  induction v with
  | nil => exact ⟨[],[],by simp [aporte,unos,ceros]⟩
  | cons i v ih =>
    by_cases h : aporte (i::v) < 3^unos (i::v)
    · exact ⟨[],i::v,rfl,h,by simpa [unos,ceros] using h.le,by simp [unos,ceros]⟩
    obtain ⟨e,t,d,p,f,g⟩ := ih
    refine ⟨i::e,t,by rw [List.cons_append,d],p,?_⟩
    cases i <;> simp only [unos,ceros,aporte,pow_succ] at h ⊢
    · constructor <;> nlinarith
    · constructor <;> nlinarith

theorem corte (v : Pal) : ∃ e t : Pal,
    v = e++t ∧ aporte t < 3^unos t ∧ e.length ≤ 4*ceros e := by
  obtain ⟨e,t,h,a,_,f⟩ := corte_interno v
  rw [h,unos_suma,Nat.add_comm,pow_add,mul_assoc] at f
  have z := cuota (Nat.le_of_mul_le_mul_left f (by positivity))
  exact ⟨e,t,h,a,by have := largo e; omega⟩

end TramoFinal

#print axioms TramoFinal.cuota
#print axioms TramoFinal.pocos_ceros
#print axioms TramoFinal.corte
