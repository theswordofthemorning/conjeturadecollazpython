import CodexBAvocetasLaImagenDeBloquesEnteros

/- Codex B · R1490 · Avocetas. El número de destinos de un bloque completo admite una cota entera con un factor tres de ahorro por cada sesenta y cuatro pasos. -/
namespace CodexBAvocetasUnFactorTresCadaSesentaYCuatro
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasDosSumandosParaLaImagen (destinos pesadas corte)
open CodexBAvocetasLasDosRazonesDeLaImagen (poco)
open CodexBAvocetasCuantasSalidasPuedeTenerUnPiso (muchas)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence precede)
open CodexBAvocetasElSumandoDeLaColumna (ultimo)
open CodexBAvocetasLasPrimerasImagenesMaximas (pleno)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo positivo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
variable {P R U₀ X₀ Z₀ : Finset ℕ}
open CodexBAvocetasLosPrimerosPasosDeVariasOrbitas (tramos esta)
open CodexBAvocetasCuantoPuedeCubrirUnaFamilia (Visitan cubre)
open CodexBAvocetasDosListasParaElMismoDestino (conPlazo libres con sin menos visita)
open CodexBAvocetasLaComparacionSinRelojParaElSocio (compara)
open CodexBAvocetasLaImagenDeBloquesEnteros (mapa)

theorem paso (p : 0<a) (l : 3*a^64≤b^64) (t : x*b^(64*k)≤2^(64*k)*a^(64*k)) :
    x*3^k≤2^(64*k) := by
  have v := Nat.pow_le_pow_left l k
  rw [mul_pow,←pow_mul,←pow_mul] at v
  have h := (Nat.mul_le_mul_left x v).trans t
  rw [←mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

theorem imagen (k : ℕ) : (destinos (64*k)).card*3^k≤2*2^(64*k) := by
  have a := paso (by decide) (by decide : 3*29^64≤30^64) (poco (64*k))
  have b := paso (by decide) (by decide : 3*50^64≤51^64) (muchas (64*k))
  have t := Nat.mul_le_mul_right (3^k) (corte (64*k))
  rw [add_mul] at t
  omega

end CodexBAvocetasUnFactorTresCadaSesentaYCuatro
#print axioms CodexBAvocetasUnFactorTresCadaSesentaYCuatro.paso
#print axioms CodexBAvocetasUnFactorTresCadaSesentaYCuatro.imagen
