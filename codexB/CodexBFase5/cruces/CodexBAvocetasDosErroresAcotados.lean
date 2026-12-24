import CodexBAvocetasNormalizarLaPrimeraPareja

/- Codex B · R770 · Avocetas. Al multiplicar por el paso de la progresión se separa el múltiplo de C. Aun después de igualar denominadores, el error no supera dos por dieciocho a la n. -/
namespace CodexBAvocetasDosErroresAcotados
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasNormalizarLaPrimeraPareja (Normal)
open CodexBAvocetasCuatroEnProgresion (punto Cuatro)
open CodexBAvocetasUnaSolaPotenciaDeDos (Razon)
open CodexBAvocetasRestosDeUnaRecta (resto)
open CodexBAvocetasLaConstanteDeUnaPalabra (cota)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {n k m x C p q u h a : ℕ}

def error (k x C h a r : ℕ) : ℤ := h*((2:ℤ)^k*iterar k (x+C*r))-
  C*(3^peso k (x+C*r)*punto a h r:ℤ)

theorem separa (k x C h a r : ℕ) :
    error k x C h a r=3^peso k (x+C*r)*((h:ℤ)*x-C*a)+h*resto k (x+C*r) := by
  unfold error punto resto
  push_cast
  ring

theorem estima (z : Normal n x C p q u h a) (l : k≤n) (r : ℕ) :
    |error k x C h a r|≤2*(9:ℤ)^n := by
  obtain ⟨b,c,d⟩ := cota l (x+C*r)
  have f : (h:ℤ)≤3^n := by exact_mod_cast z.chico
  rw [separa]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg b,abs_of_nonneg (show (0:ℤ)≤h by positivity),
    abs_of_nonneg (show (0:ℤ)≤3^peso k (x+C*r) by positivity)]
  have e := abs_le.mpr z.cerca
  have t := mul_le_mul d e (abs_nonneg _) (by positivity)
  have v := mul_le_mul f c b (by positivity)
  rw [show (9:ℤ)^n=3^n*3^n by rw [←mul_pow];rfl]
  omega

theorem cruza (z : Normal n x C p q u h a) (l : k≤n) (v : m≤n) (r : ℕ) :
    |(2:ℤ)^m*error k x C h a r|≤2*18^n := by
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤2^m)]
  calc
    _ ≤ 2^n*(2*(9:ℤ)^n) :=
      mul_le_mul (pow_le_pow_right₀ (by decide) v) (estima z l r) (abs_nonneg _) (by positivity)
    _ = _ := by rw [mul_left_comm,←mul_pow];rfl

end CodexBAvocetasDosErroresAcotados
#print axioms CodexBAvocetasDosErroresAcotados.separa
#print axioms CodexBAvocetasDosErroresAcotados.estima
#print axioms CodexBAvocetasDosErroresAcotados.cruza
