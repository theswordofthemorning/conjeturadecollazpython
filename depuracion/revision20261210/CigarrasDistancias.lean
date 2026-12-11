import VicunasCorte
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.Ring.Abs

namespace CigarrasDistancias

/-- Al sumar sobre un bloque completo de desplazamientos, cada pareja de
    residuos aparece una vez. La función puede depender de ambas palabras. -/
theorem suma_de_parejas {G M : Type*} [Fintype G] [AddCommGroup G]
    [AddCommMonoid M] (F : G → G → M) (a : G) :
    (∑ x : G, ∑ d : G, F x (x + a + d)) = ∑ x : G, ∑ y : G, F x y := by
  apply Finset.sum_congr rfl
  intro x _
  exact Fintype.sum_equiv (Equiv.addLeft (x + a)) _ _ (fun _ => rfl)

/-- Se necesita una igualdad de pendientes para que desaparezca el parámetro
    inicial; los dos aditivos acotan toda distancia admisible a esa fecha. -/
theorem distancia_en_una_fusion (j s : ℕ) (d b c : ℤ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hb' : b ≤ (3:ℤ)^j) (hc' : c ≤ (3:ℤ)^j)
    (he : (3:ℤ)^s*d = b-c) : |d| ≤ (3:ℤ)^j := by
  have hp : (1:ℤ) ≤ 3^s := by
    have h : (0:ℤ) < 3^s := by positivity
    omega
  have hbc : |b-c| ≤ (3:ℤ)^j := abs_le.mpr ⟨by omega, by omega⟩
  calc
    |d| = 1*|d| := by ring
    _ ≤ (3:ℤ)^s*|d| := mul_le_mul_of_nonneg_right hp (abs_nonneg _)
    _ = |(3:ℤ)^s*d| := by rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ 3^s)]
    _ = |b-c| := by rw [he]
    _ ≤ (3:ℤ)^j := hbc

/-- El mismo prefijo para un múltiplo de 2^k conserva los pesos y transforma
    exactamente el desplazamiento, también al usar la semilla inferior primero. -/
theorem prefijo_compartido (k x v : ℕ) :
    VicunasMenores.I k (x+2^k*v) = VicunasMenores.I k x + 3^(VicunasMenores.S k x)*v ∧
    VicunasMenores.S k (x+2^k*v) = VicunasMenores.S k x := VicunasMenores.traslado k x v

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 10000 in
theorem margenes_ventana :
    (3:ℕ)^96 < 2^155 ∧ 2*3^9*981^600 < 1000^600 ∧
    27^20*3^3 < 32^20 ∧ 160000 < 9*20000 := by decide

end CigarrasDistancias

#print axioms CigarrasDistancias.suma_de_parejas
#print axioms CigarrasDistancias.distancia_en_una_fusion
#print axioms CigarrasDistancias.prefijo_compartido
#print axioms CigarrasDistancias.margenes_ventana
