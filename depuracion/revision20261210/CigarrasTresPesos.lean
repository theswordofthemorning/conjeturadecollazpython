import CigarrasOrdenCola

namespace CigarrasTresPesos

/-- En cada cilindro, una prolongación da tres bits y la otra sus complementos.
    La elección de los tres bits puede depender de todo el prefijo. -/
inductive Arbol : ℕ → Type where
  | hoja : Arbol 0
  | rama {n : ℕ} (a b c : Bool) (izquierda derecha : Arbol n) : Arbol (n+1)

def bit : Bool → ℤ
  | false => 0
  | true => 1

theorem bordes_bit (a : Bool) : 0 ≤ bit a ∧ bit a ≤ 1 := by cases a <;> decide

/-- Número de prolongaciones completas que alcanzan ambos umbrales
    antes de empatar. Al acertar cuentan todas las prolongaciones restantes. -/
def exitos {n : ℕ} (t : Arbol n) (m g j : ℤ) : ℤ :=
  match t with
  | .hoja => if m ≤ g ∧ m ≤ j then 1 else 0
  | @Arbol.rama n a b c iz de =>
    if m ≤ g ∧ m ≤ j then (2:ℤ)^(n+1)
    else if g ≤ 0 ∨ j ≤ 0 then 0
    else
      let x := bit b - bit a
      let y := bit c - bit b
      exitos iz m (g+x) (j+y) + exitos de m (g-x) (j-y)

theorem cota_umbral {n : ℕ} (t : Arbol n) (m g j : ℤ)
    (hm : 0 < m) (hg : 0 ≤ g) (hj : 0 ≤ j) :
    m^2 * exitos t m g j ≤ (2:ℤ)^n * g * j := by
  induction t generalizing g j with
  | hoja =>
    simp only [exitos, pow_zero, one_mul]
    split_ifs with h
    · obtain ⟨hmg, hmj⟩ := h
      rw [mul_one, pow_two]
      exact mul_le_mul hmg hmj hm.le hg
    · simpa using mul_nonneg hg hj
  | @rama n a b c iz de ihiz ihde =>
    simp only [exitos]
    split_ifs with h h0
    · obtain ⟨hmg, hmj⟩ := h
      have hprod : m^2 ≤ g*j := by
        rw [pow_two]
        exact mul_le_mul hmg hmj hm.le hg
      calc
        m^2 * 2^(n+1) = 2^(n+1) * m^2 := mul_comm _ _
        _ ≤ 2^(n+1) * (g*j) := mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = _ := by ring
    · simpa using mul_nonneg (mul_nonneg (by positivity : (0:ℤ) ≤ 2^(n+1)) hg) hj
    · have ha := bordes_bit a
      have hb := bordes_bit b
      have hc := bordes_bit c
      let x := bit b - bit a
      let y := bit c - bit b
      have hxy : x*y ≤ 0 :=
        CigarrasCola.incrementos_de_tres_bits _ _ _ ha.1 ha.2 hb.1 hb.2 hc.1 hc.2
      have izq := ihiz (g+x) (j+y) (by dsimp [x]; omega) (by dsimp [y]; omega)
      have der := ihde (g-x) (j-y) (by dsimp [x]; omega) (by dsimp [y]; omega)
      have suma : (g+x)*(j+y) + (g-x)*(j-y) ≤ 2*g*j := by nlinarith only [hxy]
      change m^2*(exitos iz m (g+x) (j+y) + exitos de m (g-x) (j-y)) ≤ _
      calc
        _ = m^2*exitos iz m (g+x) (j+y) + m^2*exitos de m (g-x) (j-y) := by ring
        _ ≤ 2^n*(g+x)*(j+y) + 2^n*(g-x)*(j-y) := add_le_add izq der
        _ = 2^n*((g+x)*(j+y)+(g-x)*(j-y)) := by ring
        _ ≤ 2^n*(2*g*j) := mul_le_mul_of_nonneg_left suma (by positivity)
        _ = _ := by ring

end CigarrasTresPesos

#print axioms CigarrasTresPesos.bordes_bit
#print axioms CigarrasTresPesos.cota_umbral
