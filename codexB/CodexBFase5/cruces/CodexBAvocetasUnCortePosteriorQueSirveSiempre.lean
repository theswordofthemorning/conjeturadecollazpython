import CodexBAvocetasUnFactorTresCadaSesentaYCuatro

/- Codex B · R1491 · Avocetas. Después de un número lineal de pasos se ahorra el factor necesario incluso al cubrir intervalos incompletos. -/
namespace CodexBAvocetasUnCortePosteriorQueSirveSiempre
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
open CodexBAvocetasUnFactorTresCadaSesentaYCuatro (imagen)

def plazo (d : ℕ) := 64*(d+8)

theorem factor (d : ℕ) : 8*2^d*(plazo d+1)≤3^(d+8) := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d+1+8=d+8+1 by omega,pow_succ 3,pow_succ 2]
    have t : 2*(plazo (d+1)+1)≤3*(plazo d+1) := by unfold plazo;omega
    calc
      _ = 8*2^d*(2*(plazo (d+1)+1)) := by ring
      _ ≤ 8*2^d*(3*(plazo d+1)) := Nat.mul_le_mul_left _ t
      _ = 8*2^d*(plazo d+1)*3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem escala (d : ℕ) : 4*2^d*((plazo d+1)*(destinos (plazo d)).card)≤2^(plazo d) := by
  have f := Nat.mul_le_mul_right (destinos (plazo d)).card (factor d)
  have t := imagen (d+8)
  change (destinos (plazo d)).card*3^(d+8)≤2*2^(plazo d) at t
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
  calc
    _ = 8*2^d*(plazo d+1)*(destinos (plazo d)).card := by ring
    _ ≤ _ := f
    _ = (destinos (plazo d)).card*3^(d+8) := mul_comm ..
    _ ≤ _ := t

end CodexBAvocetasUnCortePosteriorQueSirveSiempre
#print axioms CodexBAvocetasUnCortePosteriorQueSirveSiempre.factor
#print axioms CodexBAvocetasUnCortePosteriorQueSirveSiempre.escala
