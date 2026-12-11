import CigarrasOrdenCola

namespace VicunasAditivoMaximo

/-- Palabra directa: el paso de la cabeza es el último que se añade al invertir. -/
def impares : List Bool → ℕ
  | [] => 0
  | b::w => impares w + if b then 1 else 0

def aditivo : List Bool → ℕ
  | [] => 0
  | b::w => 2*aditivo w + if b then 3^(impares w) else 0

def ganancia (w : List Bool) : ℚ := (3:ℚ)^(impares w)/2^w.length

def suma : List Bool → ℚ
  | [] => 0
  | b::w => suma w + if b then ganancia (true::w) else 0

theorem identidad (w : List Bool) :
    (3:ℚ)*(aditivo w)/2^w.length = suma w := by
  induction w with
  | nil => simp [aditivo,suma]
  | cons b w ih =>
    cases b <;> simp [aditivo,suma,ganancia,impares,List.length_cons,pow_succ] at *
    all_goals (rw [← ih]; ring)

def acotada (m : ℚ) : List Bool → Prop
  | [] => True
  | b::w => acotada m w ∧ (b = true → ganancia (b::w) ≤ m)

theorem suma_acotada (w : List Bool) (m : ℚ) (ha : acotada m w) :
    suma w ≤ impares w * m := by
  induction w with
  | nil => simp [suma,impares]
  | cons b w ih =>
    obtain ⟨hp,hb⟩ := ha
    specialize ih hp
    cases b
    · simpa [suma,impares] using ih
    · have hh := hb rfl
      simp [suma,impares,Nat.cast_add,add_mul]
      linarith

/-- Cota del numerador para toda palabra cuya ganancia sea al menos α·m. -/
theorem candidato (w : List Bool) (m α : ℚ) (hp : 0 ≤ α) (ha : acotada m w)
    (hc : α*m ≤ ganancia w) :
    3*α*aditivo w ≤ impares w * (3:ℚ)^(impares w) := by
  have hd : (0:ℚ) < 2^w.length := by positivity
  rw [ganancia, le_div_iff₀ hd] at hc
  have hs := suma_acotada w m ha
  rw [← identidad w, div_le_iff₀ hd] at hs
  calc
    3*α*(aditivo w:ℚ) = α*(3*aditivo w) := by ring
    _ ≤ α*((impares w:ℚ)*m * 2^w.length) := mul_le_mul_of_nonneg_left hs hp
    _ = (impares w:ℚ)*(α*m*2^w.length) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

end VicunasAditivoMaximo

#print axioms VicunasAditivoMaximo.identidad
#print axioms VicunasAditivoMaximo.suma_acotada
#print axioms VicunasAditivoMaximo.candidato
