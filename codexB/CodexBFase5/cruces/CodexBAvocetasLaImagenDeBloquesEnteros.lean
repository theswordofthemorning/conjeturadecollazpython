import CodexBAvocetasLaComparacionSinRelojParaElSocio

/- Codex B · R1489 · Avocetas. Las salidas a H pasos desde M bloques binarios completos se cuentan a partir de la imagen de un bloque y de H más uno pesos. -/
namespace CodexBAvocetasLaImagenDeBloquesEnteros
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

def mapa (H N : ℕ) := (range N).image (iterar H)

theorem cubre (l : N≤M*2^H) :
    mapa H N⊆ ((destinos H) ×ˢ ((range (H+1)) ×ˢ (range M))).image
      (fun z=>z.1+3^z.2.1*z.2.2) := by
  intro y a
  obtain ⟨n,t,rfl⟩ := mem_image.mp a
  have p := Nat.mod_lt n (by positivity : 0<2^H)
  have u := (Nat.div_lt_iff_lt_mul (by positivity : 0<2^H)).mpr ((mem_range.mp t).trans_le l)
  let i := n%2^H
  have b : iterar H i∈destinos H := mem_image.mpr ⟨i,mem_range.mpr p,rfl⟩
  refine mem_image.mpr ⟨(iterar H i,peso H i,n/2^H),mem_product.mpr
    ⟨b,mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (pocos H i)),mem_range.mpr u⟩⟩,?_⟩
  change iterar H i+3^peso H i*(n/2^H)=iterar H n
  rw [←(alzar H i (n/2^H)).1]
  dsimp [i]
  rw [Nat.mod_add_div]

theorem cota (l : N≤M*2^H) :
    (mapa H N).card≤(destinos H).card*((H+1)*M) := by
  refine ((card_le_card (cubre l)).trans card_image_le).trans ?_
  rw [card_product,card_product,card_range,card_range]

end CodexBAvocetasLaImagenDeBloquesEnteros
#print axioms CodexBAvocetasLaImagenDeBloquesEnteros.cubre
#print axioms CodexBAvocetasLaImagenDeBloquesEnteros.cota
