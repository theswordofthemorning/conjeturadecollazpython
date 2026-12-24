import CodexBAvocetasMenosDeLaMitadEnLaImagenPosterior

/- Codex B · R1494 · Avocetas. Al permitir cualquier hora al socio menor, los ganadores restantes tienen proporción al menos inversa lineal entre los ganadores en plazo. -/
namespace CodexBAvocetasElCosteDeRetirarElPlazo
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
open CodexBAvocetasUnCortePosteriorQueSirveSiempre (plazo escala)
open CodexBAvocetasColumnasGarantizadasEnCadaBloque (bloques)
open CodexBAvocetasMenosDeLaMitadEnLaImagenPosterior (cotas corto mitad)

theorem compara (p : 0<d) (t : 2^(plazo d)≤N) :
    (conPlazo d N).card≤2*(plazo d-d)*(libres d N).card := by
  have a := CodexBAvocetasLaComparacionSinRelojParaElSocio.compara d N (plazo d-d)
  rw [Nat.add_sub_of_le (corto d)] at a
  have b := mitad p t
  unfold mapa at b
  rw [mul_assoc]
  omega

def factor (d : ℕ) := 2^(d+2)*(plazo d-d)

theorem densidad (p : 0<d) (t : 2^(plazo d)≤N) :
    N<factor d*(libres d N).card := by
  obtain ⟨a,b⟩ := cotas t rfl
  rw [mul_assoc] at b
  refine b.trans_le ?_
  calc
    _ ≤ 2*(2^d*(conPlazo d N).card) := Nat.mul_le_mul_left _ (bloques p (corto d) a)
    _ ≤ 2*(2^d*(2*(plazo d-d)*(libres d N).card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (compara p t))
    _ = _ := by rw [factor,pow_add];ring

theorem superan (p : 0<d) (K : ℕ) : ∃N,K<(libres d N).card := by
  let N := max (2^(plazo d)) (factor d*K)
  refine ⟨N,lt_of_not_ge ?_⟩
  intro h
  exact (densidad p (le_max_left ..)).not_ge ((Nat.mul_le_mul_left (factor d) h).trans
    (le_max_right ..))

end CodexBAvocetasElCosteDeRetirarElPlazo
#print axioms CodexBAvocetasElCosteDeRetirarElPlazo.compara
#print axioms CodexBAvocetasElCosteDeRetirarElPlazo.densidad
#print axioms CodexBAvocetasElCosteDeRetirarElPlazo.superan
