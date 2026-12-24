import CodexBAvocetasDosListasParaElMismoDestino

/- Codex B · R1488 · Avocetas. La pérdida al retirar el plazo del socio está gobernada por la imagen de un corte posterior. -/
namespace CodexBAvocetasLaComparacionSinRelojParaElSocio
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

theorem destinos (d N : ℕ) :
    ((conPlazo d N).image (iterar d)).card=(conPlazo d N).card := by
  apply card_image_of_injOn
  intro x p n l e
  exact ((con.mp p).2 d le_rfl _ e.symm).antisymm ((con.mp l).2 d le_rfl _ e)

theorem llegan (d N : ℕ) :
    Visitan (libres d N) ((conPlazo d N).image (iterar d)) := by
  intro y b
  obtain ⟨n,a,rfl⟩ := mem_image.mp b
  exact visita a

theorem recorta (d N h : ℕ) :
    ((conPlazo d N).image (iterar d)).image (iterar h) ⊆
      (range N).image (iterar (d+h)) := by
  intro y a
  obtain ⟨x,b,rfl⟩ := mem_image.mp a
  obtain ⟨n,t,rfl⟩ := mem_image.mp b
  exact mem_image.mpr ⟨n,mem_range.mpr (con.mp t).1.2,sumar ..⟩

theorem compara (d N h : ℕ) :
    (conPlazo d N).card≤((range N).image (iterar (d+h))).card+h*(libres d N).card := by
  have t := cubre (llegan d N) h
  rw [destinos] at t
  exact t.trans (Nat.add_le_add_right (card_le_card (recorta ..)) _)

end CodexBAvocetasLaComparacionSinRelojParaElSocio
#print axioms CodexBAvocetasLaComparacionSinRelojParaElSocio.destinos
#print axioms CodexBAvocetasLaComparacionSinRelojParaElSocio.llegan
#print axioms CodexBAvocetasLaComparacionSinRelojParaElSocio.recorta
#print axioms CodexBAvocetasLaComparacionSinRelojParaElSocio.compara
