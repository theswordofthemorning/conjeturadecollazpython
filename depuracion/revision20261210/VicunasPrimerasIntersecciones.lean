import VicunasMenores

namespace VicunasMenores.Intersecciones

theorem suma_pasos (p q x : ℕ) : I (p + q) x = I q (I p x) := by
  induction p generalizing x with
  | zero => simp [I]
  | succ p ih => simpa only [Nat.succ_add, I] using ih (T x)

def SeCruzan (a b : ℕ) : Prop := ∃ i j, I i a = I j b

theorem rama_de_cada_impar (k : ℕ) :
    T (2*k+1) = 3*k+2 ∧ T (6*k+4) = 3*k+2 := by
  constructor <;> unfold T <;> split <;> omega

theorem confluencia_transitiva {a b c : ℕ}
    (hab : SeCruzan a b) (hbc : SeCruzan b c) : SeCruzan a c := by
  obtain ⟨i, j, h⟩ := hab
  obtain ⟨p, q, k⟩ := hbc
  refine ⟨i+p, q+j, ?_⟩
  rw [suma_pasos, suma_pasos, h, ← k, ← suma_pasos, ← suma_pasos,
    Nat.add_comm j p]

/-- Dos predecesores distintos se encuentran en un entero de forma 3k+2. -/
theorem ramas_del_atajo (a b : ℕ) (distintos : a ≠ b) (cita : T a = T b) :
    ∃ k, T a = 3*k+2 ∧
      ((a = 2*k+1 ∧ b = 6*k+4) ∨ (b = 2*k+1 ∧ a = 6*k+4)) := by
  by_cases ha : a%2=0 <;> by_cases hb : b%2=0 <;>
    simp only [T, ha, hb, if_pos, if_false] at cita ⊢
  · omega
  · exact ⟨b/2, by omega, Or.inr ⟨by omega, by omega⟩⟩
  · exact ⟨a/2, by omega, Or.inl ⟨by omega, by omega⟩⟩
  · omega

end VicunasMenores.Intersecciones

#print axioms VicunasMenores.Intersecciones.confluencia_transitiva
#print axioms VicunasMenores.Intersecciones.rama_de_cada_impar
#print axioms VicunasMenores.Intersecciones.ramas_del_atajo
