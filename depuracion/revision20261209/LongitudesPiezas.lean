import Pandas

namespace LongitudesPiezas

/-- Exceso de impares en una pieza de longitud entera no negativa. -/
theorem exceso (n l : ℤ) :
    l-2*((n+l+1)/2-(n+1)/2) =
      (if l%2=0 then 0 else if n%2=1 then 1 else -1) := by
  split_ifs <;> omega

theorem dos (y x z : ℤ) (hx : y ≤ x) (h : 2*z=3*x+1) (hs : 3*x+1 < 4*y) :
    3*y+1 ≤ 2*z ∧ z < 2*y ∧ z%3=2 ∧ x%2=1 := by omega

theorem cuatro (y x z : ℤ) (hx : x < 2*y) (h : 4*z=3*x+1) (hs : 4*y ≤ 3*x+1) :
    y ≤ z ∧ 4*z < 6*y+1 ∧ z%3=1 ∧ x%4=1 := by omega

theorem vuelta_dos (y z : ℤ) (h : z%3=2) (hi : 3*y+1 ≤ 2*z) (hf : z < 2*y) :
    let x := (2*z-1)/3
    y ≤ x ∧ 3*x+1 < 4*y ∧ 2*z=3*x+1 := by dsimp; omega

theorem vuelta_cuatro (y z : ℤ) (h : z%3=1) (hi : y ≤ z) (hf : 4*z < 6*y+1) :
    let x := (4*z-1)/3
    x < 2*y ∧ 4*y ≤ 3*x+1 ∧ 4*z=3*x+1 := by dsimp; omega

theorem destino_partido (y z : ℤ) : 4*z < 6*y+1 ↔ ¬(3*y+1 ≤ 2*z) := by omega

theorem peso (x z s : ℝ) (hx : 0 < x) (hz : 0 < z) (hs : s*z=3*x+1) :
    s/x-3/z=1/(x*z) := by
  field_simp
  nlinarith

theorem estrecha :
    (3^12 : ℚ)/2^19 > 1 ∧ (3^17 : ℚ)/2^27 < 1 ∧
    ((3^12 : ℚ)/2^19)/((3^17 : ℚ)/2^27) = 256/243 ∧
    (256:ℚ)/243 < 1065/1000 := by norm_num

theorem triangulo_par (w : ℤ) :
    (9*(2*w)+2)/2 = 9*w+1 := by omega

theorem triangulo_impar (w : ℤ) :
    (3*(2*w+1)+1)/2 = 3*w+2 ∧
    (3*(9*(2*w+1)+2)+1)/2 = 9*(3*w+2)-1 := by omega

theorem cruces_disjuntos (a b x d : ℤ) (hab : a+d ≤ b) (hx : x ≤ a) :
    ¬ (b < x+d) := by omega

end LongitudesPiezas

#print axioms LongitudesPiezas.exceso
#print axioms LongitudesPiezas.dos
#print axioms LongitudesPiezas.cuatro
#print axioms LongitudesPiezas.vuelta_dos
#print axioms LongitudesPiezas.vuelta_cuatro
#print axioms LongitudesPiezas.destino_partido
#print axioms LongitudesPiezas.peso
#print axioms LongitudesPiezas.estrecha

#print axioms LongitudesPiezas.triangulo_par
#print axioms LongitudesPiezas.triangulo_impar
#print axioms LongitudesPiezas.cruces_disjuntos
