import CodexBAvocetasLosPrimerosPasosDeVariasOrbitas

/- Codex B · R1486 · Avocetas. Para cualquier conjunto finito de valores visitados por una familia finita de orígenes, una imagen tras h pasos pierde a lo sumo h valores por origen. -/
namespace CodexBAvocetasCuantoPuedeCubrirUnaFamilia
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

def Visitan (X Z : Finset ℕ) := ∀z∈Z,∃x∈X,∃k,iterar k x=z

theorem acotado (v : Visitan X₀ Z₀) :
    ∃K,∀z∈Z₀,∃x∈X₀,∃k<K,iterar k x=z := by
  induction Z₀ using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert z s _ ih =>
    obtain ⟨x,a,k,e⟩ := v z (mem_insert_self ..)
    obtain ⟨K,t⟩ := ih (fun y b=>v y (mem_insert_of_mem b))
    refine ⟨max K (k+1),fun y b=>?_⟩
    rcases mem_insert.mp b with u|u
    · exact ⟨x,a,k,by omega,e.trans u.symm⟩
    obtain ⟨n,p,j,l,g⟩ := t y u
    exact ⟨n,p,j,by omega,g⟩

theorem cubre (v : Visitan X₀ Z₀) (h : ℕ) :
    Z₀.card≤(Z₀.image (iterar h)).card+h*X₀.card := by
  obtain ⟨K,t⟩ := acotado v
  apply CodexBAvocetasLaPerdidaDeUnaImagenFinita.hereda _ _ (CodexBAvocetasLosPrimerosPasosDeVariasOrbitas.cota X₀ K h)
  intro y b
  obtain ⟨n,p,j,l,rfl⟩ := t y b
  exact esta p l

end CodexBAvocetasCuantoPuedeCubrirUnaFamilia
#print axioms CodexBAvocetasCuantoPuedeCubrirUnaFamilia.acotado
#print axioms CodexBAvocetasCuantoPuedeCubrirUnaFamilia.cubre
