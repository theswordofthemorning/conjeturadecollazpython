import CodexBAvocetasColumnasGarantizadasEnCadaBloque

/- Codex B · R1493 · Avocetas. Tras el corte auxiliar, el número de destinos es como máximo la mitad de los ganadores en plazo, también en el último bloque incompleto. -/
namespace CodexBAvocetasMenosDeLaMitadEnLaImagenPosterior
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

theorem cotas (t : 2^H≤N) (e : M=N/(2^H)) :
    M*2^H≤N ∧ N<2*M*2^H := by
  subst M
  have q : 0<2^H := by positivity
  have a := Nat.div_pos t q
  have l := (Nat.div_lt_iff_lt_mul q).mp
    (by omega : N/2^H<2*(N/2^H))
  exact ⟨Nat.div_mul_le_self ..,l⟩

theorem ahorro (u : N≤2*M*2^(plazo d)) :
    2^d*(2*(mapa (plazo d) N).card)≤M*2^(plazo d) := by
  have a := CodexBAvocetasLaImagenDeBloquesEnteros.cota u
  calc
    _ ≤ 2^d*(2*((destinos (plazo d)).card*((plazo d+1)*(2*M)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)
    _ = M*(4*2^d*((plazo d+1)*(destinos (plazo d)).card)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left M (escala d)

theorem corto (d : ℕ) : d≤plazo d := by unfold plazo;omega

theorem mitad (p : 0<d) (t : 2^(plazo d)≤N) :
    2*(mapa (plazo d) N).card≤(conPlazo d N).card := by
  obtain ⟨a,b⟩ := cotas t rfl
  exact Nat.le_of_mul_le_mul_left ((ahorro b.le).trans (bloques p (corto d) a))
    (by positivity)

end CodexBAvocetasMenosDeLaMitadEnLaImagenPosterior
#print axioms CodexBAvocetasMenosDeLaMitadEnLaImagenPosterior.cotas
#print axioms CodexBAvocetasMenosDeLaMitadEnLaImagenPosterior.ahorro
#print axioms CodexBAvocetasMenosDeLaMitadEnLaImagenPosterior.corto
#print axioms CodexBAvocetasMenosDeLaMitadEnLaImagenPosterior.mitad
