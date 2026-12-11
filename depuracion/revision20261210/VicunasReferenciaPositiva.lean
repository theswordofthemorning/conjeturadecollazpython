import VicunasMenores

namespace VicunasMenores

/-- El testigo en una referencia positiva cae en un intervalo finito. -/
theorem cota_testigo_referencia (a g p y : ℚ) (ha : 0 ≤ a) (hp : p ≤ g)
    (hy : g*a ≤ y) : p*a ≤ y :=
  (mul_le_mul_of_nonneg_right hp ha).trans hy

/-- Menor pendiente inversa: en la progresión la desigualdad llega a ser estricta. -/
theorem transporte_estricto (a m b c k : ℕ) (h : b < c) (hk : a < k) :
    a+b*k < m+c*k := by
  have hbc : (b+1)*k ≤ c*k := Nat.mul_le_mul_right k h
  rw [Nat.add_mul, Nat.one_mul] at hbc
  omega

theorem transporte_empatado (a m b k : ℕ) (h : a < m) :
    a+b*k < m+b*k := by omega

/-- Casos de ambos sectores, calculados por el núcleo con el atajo I y la cuenta S. -/
theorem citas_en_referencias :
    I 27 375231 = I 27 (375231-4) ∧ S 27 375231 = S 27 (375231-4) ∧
    I 38 480495 = I 38 (480495-4) ∧ S 38 480495 = S 38 (480495-4) ∧
    I 31 501759 = I 31 (501759-4) ∧ S 31 501759 = S 31 (501759-4) ∧
    I 20 521343 = I 20 (521343-4) ∧ S 20 521343 = S 20 (521343-4) ∧
    I 36 523807 = I 36 (523807-4) ∧ S 36 523807 = S 36 (523807-4) := by
  decide +kernel

end VicunasMenores

#print axioms VicunasMenores.cota_testigo_referencia
#print axioms VicunasMenores.transporte_estricto
#print axioms VicunasMenores.transporte_empatado
#print axioms VicunasMenores.citas_en_referencias
