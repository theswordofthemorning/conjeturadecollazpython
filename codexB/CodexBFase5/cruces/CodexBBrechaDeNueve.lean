import CodexBNoventaYOcho

/- Codex B · En nueve unidades de 14 pasos no se aproximan las
   dos pendientes relativas a menos de una parte entre 500. -/
namespace CodexBBrechaDeNueve
variable {i j a b c k n m : ℕ}

def Separa (a b : ℕ) := 501*a≤500*b ∨ 501*b≤500*a

theorem escala (c : ℕ) (h : Separa a b) : Separa (c*a) (c*b) := by
  unfold Separa
  rw [mul_left_comm 501 c,mul_left_comm 500 c,mul_left_comm 501 c,mul_left_comm 500 c]
  exact h.imp (Nat.mul_le_mul_left c) (Nat.mul_le_mul_left c)

theorem cambia (h : Separa a b) : Separa b a := h.symm

def piso (n : ℕ) := if n≤5 then 9*n-1 else 9*n-2

theorem entre (h : 1≤n) (l : n≤9) :
    501*3^piso n≤500*2^(14*n) ∧ 501*2^(14*n)≤500*3^(piso n+1) := by
  interval_cases n <;> decide +kernel

theorem potencia (h : 1≤n) (l : n≤9) (m : ℕ) : Separa (2^(14*n)) (3^m) := by
  have a := entre h l
  rcases le_or_gt m (piso n) with t|t
  · exact Or.inr ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) t)).trans a.1)
  exact Or.inl (a.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) t)))

theorem residual (h : 1≤n) (l : n≤9) (a b : ℕ) : Separa (2^(14*n)*3^a) (3^b) := by
  rcases le_total a b with t|t
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le t
    rw [pow_add,mul_comm (2^_)]
    exact escala _ (potencia h l m)
  have g := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) t
  have u := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 1≤14*n)
  have w := Nat.mul_le_mul u g
  right;omega

theorem crece (h : i < j) (l : j≤9) (a b : ℕ) :
    Separa (2^(14*j)*3^a) (2^(14*i)*3^b) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h.le
  rw [mul_add,pow_add,mul_assoc]
  exact escala _ (residual (by omega) (by omega) _ _)

theorem diferencia (h : i≠j) (p : i≤9) (q : j≤9) (a b : ℕ) :
    Separa (2^(14*j)*3^a) (2^(14*i)*3^b) := by
  rcases lt_or_gt_of_ne h with t|t
  · exact crece t q _ _
  exact cambia (crece t p _ _)

end CodexBBrechaDeNueve
#print axioms CodexBBrechaDeNueve.entre
#print axioms CodexBBrechaDeNueve.diferencia
