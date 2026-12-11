import Mathlib.Tactic.Ring

namespace VicunasCitasTardias

/-- Posición en el modelo de paridades con signo y salidas impares acumuladas. -/
def recorrido : ℕ → ℤ → ℤ × ℕ
  | 0, z => (z, 0)
  | n+1, z =>
    let par := z % 2 == 0
    let (y, s) := recorrido n (if par then z/2 else (3*z+1)/2)
    (y, s + (if par then 0 else 1))

theorem componer (a b : ℕ) (z : ℤ) :
    recorrido (a+b) z =
      ((recorrido b (recorrido a z).1).1,
       (recorrido a z).2 + (recorrido b (recorrido a z).1).2) := by
  induction a generalizing z with
  | zero => simp [recorrido]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [recorrido]
    split <;> simp_all [Nat.add_assoc, Nat.add_comm]

theorem repetir (z : ℤ) (l s k : ℕ) (h : recorrido l z = (z,s)) :
    recorrido (k*l) z = (z,k*s) := by
  induction k with
  | zero => simp [recorrido]
  | succ k ih => simp [Nat.succ_mul, componer, ih, h]

theorem vueltas_positivas :
    recorrido 33 (-34) = (-34,21) ∧ recorrido 33 (-91) = (-91,21) ∧
    recorrido 33 (-271) = (-5,18) ∧ recorrido 33 (-5) = (-5,22) := by
  decide +kernel

theorem vueltas_negativas :
    recorrido 3 (-5) = (-5,2) ∧ recorrido 3 (-7) = (-7,2) ∧
    recorrido 3 (-2) = (-1,2) ∧ recorrido 3 (-1) = (-1,3) := by
  decide +kernel

theorem cierres (x : ℤ) :
    9*(3*x+11)+44 = 27*x+143 ∧ 27*(9*x+38)+361 = 243*x+1387 := by
  constructor <;> ring

set_option maxRecDepth 8192 in
theorem modelos_512 :
    (recorrido 459 (-160)).1 = -7 ∧ (recorrido 459 (-159)).1 = -5 ∧
    (recorrido 459 (-2249619540105951894465928286513)).1 = -1 ∧
    (recorrido 555 (-150)).1 = -7 ∧ (recorrido 555 (-149)).1 = -10 ∧
    (recorrido 555 (-4608953417139030720744158324581525)).1 = -1 := by
  decide +kernel

end VicunasCitasTardias

#print axioms VicunasCitasTardias.componer
#print axioms VicunasCitasTardias.repetir
#print axioms VicunasCitasTardias.vueltas_positivas
#print axioms VicunasCitasTardias.vueltas_negativas
#print axioms VicunasCitasTardias.cierres
#print axioms VicunasCitasTardias.modelos_512
