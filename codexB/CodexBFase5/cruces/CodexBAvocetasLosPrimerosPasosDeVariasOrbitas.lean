import CodexBAvocetasLaPerdidaDeUnaImagenFinita

/- Codex B · R1485 · Avocetas. Un conjunto de caminos de igual largo queda cubierto por su imagen futura y sus primeros pasos, contando todos los solapamientos una sola vez. -/
namespace CodexBAvocetasLosPrimerosPasosDeVariasOrbitas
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

def tramos (X : Finset ℕ) (K : ℕ) :=
  (X ×ˢ (range K)).image (fun r=>iterar r.2 r.1)

theorem esta (a : n∈X₀) (l : k<K) : iterar k n∈tramos X₀ K :=
  mem_image.mpr ⟨(n,k),mem_product.mpr ⟨a,mem_range.mpr l⟩,rfl⟩

theorem cuenta (X : Finset ℕ) (K : ℕ) : (tramos X K).card≤K*X.card := by
  refine card_image_le.trans ?_
  rw [card_product,card_range,mul_comm]

theorem cubre (X : Finset ℕ) (K h : ℕ) :
    tramos X K ⊆ (tramos X K).image (iterar h) ∪ tramos X h := by
  intro y a
  obtain ⟨⟨n,k⟩,u,rfl⟩ := mem_image.mp a
  obtain ⟨t,b⟩ := mem_product.mp u
  have v : k<K := mem_range.mp b
  rcases lt_or_ge k h with l|l
  · exact mem_union_right _ (esta t l)
  refine mem_union_left _ (mem_image.mpr ⟨_,esta t (by omega : k-h<K),?_⟩)
  change iterar h (iterar (k-h) n)=iterar k n
  rw [←sumar,Nat.sub_add_cancel l]

theorem cota (X : Finset ℕ) (K h : ℕ) :
    (tramos X K).card≤((tramos X K).image (iterar h)).card+h*X.card :=
  ((card_le_card (cubre X K h)).trans (card_union_le ..)).trans
    (Nat.add_le_add_left (cuenta X h) _)

end CodexBAvocetasLosPrimerosPasosDeVariasOrbitas
#print axioms CodexBAvocetasLosPrimerosPasosDeVariasOrbitas.esta
#print axioms CodexBAvocetasLosPrimerosPasosDeVariasOrbitas.cuenta
#print axioms CodexBAvocetasLosPrimerosPasosDeVariasOrbitas.cubre
#print axioms CodexBAvocetasLosPrimerosPasosDeVariasOrbitas.cota
