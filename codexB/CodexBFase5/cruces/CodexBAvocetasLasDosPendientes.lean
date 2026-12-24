import CodexBAvocetasDosRestosUnError

/- Codex B · R818 · Avocetas. Las dos igualdades implican dos desigualdades homogéneas con el mismo factor de error. Se usan enteros de signo libre. -/
namespace CodexBAvocetasLasDosPendientes
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBAvocetasElPesoDeLasDosParejas (ancho)
open CodexBAvocetasLosTresOrigenes (Origen temprana)
open CodexBAvocetasLosTresPesosDelFiltro (tramo mismo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasContraccion (positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

open CodexBAvocetasLosDosRelojesFinales
open CodexBAvocetasCuatroEnProgresion (Cuatro)
variable {K w x p q r s t : ℕ}

open CodexBAvocetasDenominadorDelError (F positivo_F escala)
open CodexBAvocetasDosRestosUnError (reunion)

def Cerca (f C A L y z : ℤ) := f*|A*y-L*z|≤16*C*(A+L)

theorem cita {t n u C f y z : ℕ} (l : t≤n) (g : iterar n y=iterar t z)
    (b : u≤peso n y) (e : 2^(n-u)*f=16*C) :
    Cerca f C (3^peso n y) (2^(n-t)*3^peso t z) y z := by
  have v : (2:ℤ)^(n-u)*f=16*C := by exact_mod_cast e
  unfold Cerca
  apply le_trans (mul_le_mul_of_nonneg_left (reunion l g b) (by positivity : (0:ℤ)≤f))
  rw [←mul_assoc,mul_comm (f:ℤ),v]

theorem primera (h : Caso K w x p q r s t) :
    Cerca (F K w x) (ancho K w) (3^peso (K+4) (rama K w x p)) (2^(K+4))
      (rama K w x p) (rama K w x q) := by
  have g : iterar (K+4) (rama K w x p)=iterar 0 (rama K w x q) := by rw [h.primera,iterar]
  simpa only [tsub_zero,peso,pow_zero,mul_one] using
    cita (Nat.zero_le _) g (extremos K w x p).1 (escala K w x)

theorem segunda (h : Caso K w x p q r s t) :
    Cerca (F K w x) (ancho K w) (3^peso (K+4) (rama K w x r))
      (2^(K+4-t)*3^peso t (rama K w x s)) (rama K w x r) (rama K w x s) :=
  cita h.tiempo h.segunda (extremos K w x r).1 (escala K w x)

theorem error {f C A L y z H e : ℤ} (a : Cerca f C A L y z) (l : 0<f) (u : 0≤C)
    (b : 0<A+L) (z₀ : 0≤H) (m : 16*H≤e*f) :
    H*|A*y-L*z|≤e*C*(A+L) := by
  apply le_of_mul_le_mul_left _ l
  calc
    _ = H*(f*|A*y-L*z|) := by ring
    _ ≤ H*(16*C*(A+L)) := mul_le_mul_of_nonneg_left a z₀
    _ = 16*H*(C*(A+L)) := by ring
    _ ≤ e*f*(C*(A+L)) := mul_le_mul_of_nonneg_right m (mul_nonneg u b.le)
    _ = _ := by ring

end CodexBAvocetasLasDosPendientes
#print axioms CodexBAvocetasLasDosPendientes.cita
#print axioms CodexBAvocetasLasDosPendientes.primera
#print axioms CodexBAvocetasLasDosPendientes.segunda
#print axioms CodexBAvocetasLasDosPendientes.error
