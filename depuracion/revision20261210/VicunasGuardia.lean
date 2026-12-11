import VicunasMenores

namespace VicunasMenores

/-- Tras el impar corrector el alumno está en z y el candidato en 9z+2. -/
theorem impar_corrector (v : ℕ) :
    T (2*v) = v ∧ T (3*(2*v)+1) = 9*v+2 := by
  constructor <;> unfold T <;> split <;> omega

/-- Cuatro divisiones del candidato bastan para que el alumno quede por delante. -/
theorem cuatro_divisiones_tras_corregir (k : ℕ) :
    let z := 16*k+14
    I 3 z = I 3 (9*z+2)+1 ∧ S 3 z = 2 ∧ S 3 (9*z+2) = 0 ∧
    S 4 z = 3 ∧ S 4 (9*z+2) = 0 := by
  dsimp only
  have a : T (16*k+14) = 8*k+7 := by unfold T; split <;> omega
  have b : T (8*k+7) = 12*k+11 := by unfold T; split <;> omega
  have c : T (12*k+11) = 18*k+17 := by unfold T; split <;> omega
  have d : T (9*(16*k+14)+2) = 72*k+64 := by unfold T; split <;> omega
  have e : T (72*k+64) = 36*k+32 := by unfold T; split <;> omega
  have f : T (36*k+32) = 18*k+16 := by unfold T; split <;> omega
  simp only [I,S,a,b,c,d,e,f]
  simp [Nat.add_mod, Nat.mul_mod]

end VicunasMenores

#print axioms VicunasMenores.impar_corrector
#print axioms VicunasMenores.cuatro_divisiones_tras_corregir
