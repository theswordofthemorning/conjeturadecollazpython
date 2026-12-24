import CodexBAvocetasLaProgresionImposible

/- Codex B · R768 · Avocetas. En una palabra binaria de n pasos el resto aditivo alcanza su máximo cuando todos son impares. Se usa la cota ajustada en los dos relojes. -/
namespace CodexBAvocetasLaConstanteDeUnaPalabra
open Salidas (iterar T)
open Reinicios (peso)
open CodexBAvocetasRestosDeUnaRecta (resto cotas)
open CodexBAvocetasDosRazones (pocos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

theorem paso (x : ℕ) : (2:ℤ)*T x=3^(x%2)*(x:ℤ)+↑(x%2) := by
  rcases Nat.mod_two_eq_zero_or_one x with a|a
  · rw [T,a,pow_zero,ite_eq_left rfl]
    omega
  rw [T,a,pow_one,ite_eq_right (by decide)]
  omega

theorem suma (n x : ℕ) : resto (n+1) x=
    2*resto n (T x)+3^peso n (T x)*(↑(x%2):ℤ) := by
  rw [resto,resto,iterar,peso,pow_succ,pow_add]
  linear_combination (3:ℤ)^peso n (T x)*paso x

theorem maximo (n x : ℕ) : resto n x+2^n≤3^n := by
  induction n generalizing x with
  | zero => simp [resto,peso,iterar]
  | succ n ih =>
    have a : (3:ℤ)^peso n (T x)≤3^n :=
      pow_le_pow_right₀ (by decide) (pocos ..)
    have t := ih (T x)
    rw [suma,pow_succ,pow_succ]
    rcases Nat.mod_two_eq_zero_or_one x with e|e
    · rw [e,Nat.cast_zero,mul_zero]
      have u : (0:ℤ)≤3^n := by positivity
      omega
    rw [e,Nat.cast_one,mul_one]
    omega

theorem cota {k n : ℕ} (l : k≤n) (x : ℕ) :
    0≤resto k x ∧ resto k x≤3^n ∧ (3:ℤ)^peso k x≤3^n := by
  have t := maximo k x
  have q : (0:ℤ)≤2^k := by positivity
  exact ⟨(cotas k x).2.2.1,(by omega : resto k x≤3^k).trans
    (pow_le_pow_right₀ (by decide) l),pow_le_pow_right₀ (by decide) ((pocos ..).trans l)⟩

end CodexBAvocetasLaConstanteDeUnaPalabra
#print axioms CodexBAvocetasLaConstanteDeUnaPalabra.paso
#print axioms CodexBAvocetasLaConstanteDeUnaPalabra.suma
#print axioms CodexBAvocetasLaConstanteDeUnaPalabra.maximo
#print axioms CodexBAvocetasLaConstanteDeUnaPalabra.cota
