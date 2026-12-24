import CodexBAvocetasLaAlternativaDeLosDosPrimeros

/- Codex B · R1484 · Avocetas. Pasar a un subconjunto nunca aumenta la cantidad de valores que se pierden al aplicar una función. -/
namespace CodexBAvocetasLaPerdidaDeUnaImagenFinita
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

theorem cancela (a : P⊆R) (f : ℕ → ℕ) :
    P.card+(R.image f).card≤R.card+(P.image f).card := by
  have h : R.image f⊆(P.image f) ∪ ((R \ P).image f) := by
    intro y t
    obtain ⟨n,b,rfl⟩ := mem_image.mp t
    by_cases u : n∈P
    · exact mem_union_left _ (mem_image.mpr ⟨n,u,rfl⟩)
    exact mem_union_right _ (mem_image.mpr ⟨n,mem_sdiff.mpr ⟨b,u⟩,rfl⟩)
  have b := (card_le_card h).trans (card_union_le ..)
  have q := b.trans (Nat.add_le_add_left card_image_le _)
  have e := card_sdiff_add_card_eq_card a
  omega

theorem hereda (t : P⊆R) (f : ℕ → ℕ) (a : R.card≤(R.image f).card+B) :
    P.card≤(P.image f).card+B := by
  have := cancela t f
  omega

end CodexBAvocetasLaPerdidaDeUnaImagenFinita
#print axioms CodexBAvocetasLaPerdidaDeUnaImagenFinita.cancela
#print axioms CodexBAvocetasLaPerdidaDeUnaImagenFinita.hereda
