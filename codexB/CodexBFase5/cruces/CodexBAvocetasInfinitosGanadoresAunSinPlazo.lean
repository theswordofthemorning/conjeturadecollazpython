import CodexBAvocetasElCosteDeRetirarElPlazo

/- Codex B · R1495 · Avocetas. A fecha positiva fija hay ganadores arbitrariamente altos aunque los rivales puedan llegar a cualquier hora al destino. -/
namespace CodexBAvocetasInfinitosGanadoresAunSinPlazo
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
open CodexBAvocetasElCosteDeRetirarElPlazo (factor densidad superan)

theorem sin_techo (p : 0<d) (L : ℕ) : ∃n>L,Solo d n := by
  obtain ⟨N,h⟩ := superan p (L+1)
  by_contra! t
  have a : libres d N⊆range (L+1) := by
    intro n q
    exact mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt fun b=>t n b (sin.mp q).2))
  exact h.not_ge ((card_le_card a).trans_eq (card_range _))

theorem constante (p : 0<d) :
    ∃C,0<C ∧ ∀N≥2^(plazo d),N<C*(libres d N).card := by
  have b : d<plazo d := by unfold plazo;omega
  exact ⟨factor d,Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt b),fun _ l=>densidad p l⟩

end CodexBAvocetasInfinitosGanadoresAunSinPlazo
#print axioms CodexBAvocetasInfinitosGanadoresAunSinPlazo.sin_techo
#print axioms CodexBAvocetasInfinitosGanadoresAunSinPlazo.constante
