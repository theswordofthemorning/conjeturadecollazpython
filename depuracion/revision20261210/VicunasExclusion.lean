import VicunasMenores

namespace VicunasMenores

/-- El margen estricto paga también t/200 pasos frente a b≈t/3. -/
theorem margen_exclusion :
    (3:ℕ)^19 > 2^30 ∧ ((3:ℕ)^19)^50 > (2^30)^50*2^3 := by
  decide +kernel

/-- En la antesala del encuentro, una elección da distancia uno y pesos iguales. -/
theorem desvio_de_cita (v : ℕ) :
    I 4 (16*v+12) = 9*v+8 ∧ I 4 (3*(16*v+12)+1) = 9*v+7 ∧
    S 4 (16*v+12) = 2 ∧ S 4 (3*(16*v+12)+1) = 1 := by
  have a : T (16*v+12) = 8*v+6 := by unfold T; split <;> omega
  have b : T (8*v+6) = 4*v+3 := by unfold T; split <;> omega
  have c : T (4*v+3) = 6*v+5 := by unfold T; split <;> omega
  have d : T (6*v+5) = 9*v+8 := by unfold T; split <;> omega
  have f : T (3*(16*v+12)+1) = 72*v+56 := by unfold T; split <;> omega
  have g : T (72*v+56) = 36*v+28 := by unfold T; split <;> omega
  have h : T (36*v+28) = 18*v+14 := by unfold T; split <;> omega
  have k : T (18*v+14) = 9*v+7 := by unfold T; split <;> omega
  simp only [I, S, a, b, c, d, f, g, h, k, true_and]
  constructor <;> omega

theorem cierre_tras_impares (v : ℕ) :
    I 2 (4*v+2) = I 2 (3*(4*v+2)+2) ∧
    S 2 (4*v+2) = S 2 (3*(4*v+2)+2)+1 := by
  have a : T (4*v+2) = 2*v+1 := by unfold T; split <;> omega
  have b : T (2*v+1) = 3*v+2 := by unfold T; split <;> omega
  have c : T (3*(4*v+2)+2) = 6*v+4 := by unfold T; split <;> omega
  have d : T (6*v+4) = 3*v+2 := by unfold T; split <;> omega
  simp only [I, S, a, b, c, d, true_and]
  omega

theorem separacion_modelos (c p : ℤ) (hp : 0 ≤ p) :
    p ≤ 2*|c-2*p| ∨ p ≤ 2*|c-3*p| := by
  have h := abs_add_le (c-2*p) (-(c-3*p))
  rw [show (c-2*p) + -(c-3*p) = p by ring, abs_of_nonneg hp, abs_neg] at h
  omega

/-- Numeradores de dos ramas congeladas, evaluados en el modelo del trío. -/
theorem cierre_lejos_del_modelo (z : ℤ) (h : 8 < |z|) :
    z ≠ -1 ∧ 3*z+1 ≠ -1 ∧ 3*z+2 ≠ -1 ∧ 9*z+5 ≠ -1 := by
  rw [lt_abs] at h
  omega

theorem paso_impar_con_signo (v : ℤ) : |2*v+1| ≤ |3*v+2| := by
  by_cases h : 0 ≤ v
  · rw [abs_of_nonneg (by omega : 0 ≤ 2*v+1), abs_of_nonneg (by omega : 0 ≤ 3*v+2)]
    omega
  · rw [abs_of_nonpos (by omega : 2*v+1 ≤ 0), abs_of_nonpos (by omega : 3*v+2 ≤ 0)]
    omega

theorem margenes_por_fecha : (3:ℕ)^7 > 2^11 ∧ (3:ℕ)^5 < 2^8 := by
  decide +kernel

end VicunasMenores

#print axioms VicunasMenores.margen_exclusion
#print axioms VicunasMenores.desvio_de_cita
#print axioms VicunasMenores.cierre_tras_impares
#print axioms VicunasMenores.separacion_modelos
#print axioms VicunasMenores.cierre_lejos_del_modelo
#print axioms VicunasMenores.paso_impar_con_signo
#print axioms VicunasMenores.margenes_por_fecha
