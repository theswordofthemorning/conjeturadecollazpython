import CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria

/- Codex B · R1613 · Avocetas. Al comparar dos inversos con una misma separación basta la primera potencia de tres que supera o iguala a la de dos y la última que queda debajo o la iguala. -/
namespace CodexBAvocetasLasDosDistanciasAlMayorInverso
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva acota suma estricto)

def arriba (i : ℕ) := 3^Nat.clog 3 (2^i)
def abajo (i : ℕ) := 3^Nat.log 3 (2^i)

theorem cambio (j i n : ℕ) :
    ∃u:ℕ,inversa (j+i) n*3^u=inversa j n*2^i := by
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le
    (CodexBAvocetasElPrecioDeNoCoincidir.menor (Nat.le_add_right j i) n)
  refine ⟨u,?_⟩
  rw [inversa,inversa,e,pow_add,pow_add]
  field_simp

theorem posterior (z : inversa (j+i) n≤ inversa j n) (t : inversa j n≤1) :
    inversa (j+i) n*(arriba i:ℚ)≤2^i := by
  obtain ⟨u,e⟩ := cambio j i n
  have b : (2:ℚ)^i≤3^u := by
    apply le_of_mul_le_mul_left _ (positiva j n)
    rw [←e]
    exact mul_le_mul_of_nonneg_right z (by positivity)
  have d : arriba i≤3^u :=
    Nat.pow_le_pow_right (by decide)
      (Nat.clog_le_of_le_pow (by exact_mod_cast b : 2^i≤3^u))
  calc
    _ ≤ inversa (j+i) n*3^u := mul_le_mul_of_nonneg_left (by exact_mod_cast d) (positiva ..).le
    _ = _ := e
    _ ≤ _ := mul_le_of_le_one_left (by positivity) t

theorem anterior (z : inversa j n≤ inversa (j+i) n) (t : inversa (j+i) n≤1) :
    inversa j n*2^i≤(abajo i:ℚ) := by
  obtain ⟨u,e⟩ := cambio j i n
  have b : (3:ℚ)^u≤2^i := by
    apply le_of_mul_le_mul_left _ (positiva (j+i) n)
    rw [e]
    exact mul_le_mul_of_nonneg_right z (by positivity)
  have d : 3^u≤abajo i :=
    Nat.pow_le_pow_right (by decide)
      (Nat.le_log_of_pow_le (by decide) (by exact_mod_cast b : 3^u≤2^i))
  rw [←e]
  exact (mul_le_of_le_one_left (by positivity) t).trans (by exact_mod_cast d)

end CodexBAvocetasLasDosDistanciasAlMayorInverso
#print axioms CodexBAvocetasLasDosDistanciasAlMayorInverso.cambio
#print axioms CodexBAvocetasLasDosDistanciasAlMayorInverso.posterior
#print axioms CodexBAvocetasLasDosDistanciasAlMayorInverso.anterior
