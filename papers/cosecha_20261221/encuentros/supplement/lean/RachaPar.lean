import VentajaPar

/- Un número ilimitado de pasos impares del origen aumenta la ventaja
   tantas veces como se quiera, salvo llegada a d=0. -/
namespace VentajaPar
variable {s : Par} {i j : ℕ}

def racha : ℕ → Par → Par
  | 0,s => s
  | n+1,s => uno (racha n s)

theorem juntas (i j : ℕ) (s : Par) :
    racha (i+j) s=racha j (racha i s) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [←Nat.add_assoc,racha,ih]; rfl

theorem avanza (s : Par) (n : ℕ) : s.g ≤ (racha n s).g := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [racha]
    exact ih.trans (sube _)

theorem despues (s : Par) (h : i≤j) :
    (racha i s).g ≤ (racha j s).g := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [juntas]
  exact avanza _ _

theorem conserva_racha (h : dentro s) (n : ℕ) : dentro (racha n s) := by
  induction n with
  | zero => exact h
  | succ n ih => exact conserva ih

theorem sigue_alto (h : alto s) (n : ℕ) : alto (racha n s) := by
  induction n with
  | zero => exact h
  | succ n ih => exact sin_bajar ih

theorem crece (h : s.d ≠ 0) : ∃ n, s.g < (racha n s).g := by
  by_contra! g
  have mult (n : ℕ) : (3:ℤ)^n*s.d = 2^n*(racha n s).d := by
    induction n with
    | zero => simp [racha]
    | succ n ih =>
      have a := g (n+1)
      have b := avanza s n
      have e : 2 * (racha (n+1) s).d=3*(racha n s).d := by
        rw [racha,uno] at a ⊢
        split_ifs at a ⊢ <;> simp only at a ⊢ <;> omega
      rw [pow_succ',pow_succ,mul_assoc ((2:ℤ)^n),e,mul_assoc,ih]
      ring
  let n := s.d.natAbs
  have v : 2^n ∣ 3^n * s.d.natAbs := by
    have e := congrArg Int.natAbs (mult n)
    simp only [Int.natAbs_mul,Int.natAbs_pow] at e
    exact ⟨(racha n s).d.natAbs,e⟩
  have d := ((show Nat.Coprime 2 3 by decide).pow n n).dvd_of_dvd_mul_left v
  exact (Nat.lt_two_pow_self (n:=n)).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr h) d)

theorem alternativa (s : Par) (m : ℕ) :
    ∃ n, s.g + m ≤ (racha n s).g ∨ (racha n s).d=0 := by
  induction m with
  | zero => exact ⟨0,.inl (by simp [racha])⟩
  | succ m ih =>
    obtain ⟨n,z⟩ := ih
    by_cases e : (racha n s).d=0
    · exact ⟨n,.inr e⟩
    obtain ⟨k,w⟩ := crece e
    exact ⟨n+k,.inl (by rw [juntas];omega)⟩

theorem hasta (s : Par) (G : ℤ) :
    ∃ n, ∀ j≥n, G+1 ≤ (racha j s).g ∨ (racha j s).d=0 := by
  obtain ⟨n,h⟩ := alternativa s (G+1-s.g).toNat
  refine ⟨n,?_⟩
  intro j hj
  rcases h with u|u
  · have e := despues s hj
    omega
  · right
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [juntas]
    induction k with
    | zero => exact u
    | succ k ih => simp [racha,uno,ih]

theorem suficiente (G : ℤ) (h : alto s) :
    ∃ n, ∀ j≥n, G ≤ (racha j s).g := by
  obtain ⟨n,u⟩ := hasta s G
  refine ⟨n,?_⟩
  intro j hj
  have q := (sigue_alto h j).2
  have d := u j hj
  omega

#print axioms VentajaPar.crece
#print axioms VentajaPar.hasta
#print axioms VentajaPar.suficiente
end VentajaPar
