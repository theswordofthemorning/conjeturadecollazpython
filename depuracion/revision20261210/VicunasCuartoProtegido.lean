import CigarrasOrdenCola

namespace VicunasCuartoProtegido

def paso (d z : ℤ) : ℤ := if z % 2 = 0 then z / 2 else (3*z+d)/2

def iterar (d : ℤ) : ℕ → ℤ → ℤ
  | 0, z => z
  | n+1, z => iterar d n (paso d z)

theorem ancla_primera :
    iterar 545747 15 (-3967519+545747) = 12046 ∧
    iterar 545747 15 (-3967519+2*545747) = 12046 ∧
    iterar 545747 15 (-3967519+3*545747) = 12046 := by decide

theorem ancla_segunda :
    iterar 545747 20 (-4114975+545747) = 263800 ∧
    iterar 545747 20 (-4114975+2*545747) = 263800 ∧
    iterar 545747 20 (-4114975+3*545747) = 263800 := by decide

/-- Las ramas congeladas en el entero conservan positividad en el modelo. -/
theorem ramas_positivas (x : ℝ) (h : 0 < x) : 0 < x/2 ∧ 0 < (3*x+1)/2 := by
  constructor <;> linarith

theorem bloque_impar_negativo (x : ℝ) (h : x < -1) : (3*x+1)/2 < -1 := by
  linarith

/-- A pendientes iguales, el signo opuesto en un ancla excluye cualquier cita. -/
theorem exclusion_afin (m a b p : ℝ) (ha : 0 < m*p+a) (hb : m*p+b < 0)
    (x : ℝ) : m*x+a ≠ m*x+b := by
  intro h
  linarith

end VicunasCuartoProtegido

#print axioms VicunasCuartoProtegido.ancla_primera
#print axioms VicunasCuartoProtegido.ancla_segunda
#print axioms VicunasCuartoProtegido.ramas_positivas
#print axioms VicunasCuartoProtegido.bloque_impar_negativo
#print axioms VicunasCuartoProtegido.exclusion_afin
