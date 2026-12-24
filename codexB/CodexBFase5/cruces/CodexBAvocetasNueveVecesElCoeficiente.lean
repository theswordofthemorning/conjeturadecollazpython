import CodexBAvocetasLaColaDeLosPesosAltos

/- Codex B · R1320 · Avocetas. En un solo piso las preguntas originales se acotan por la cola y sus dos pesos anteriores. -/
namespace CodexBAvocetasNueveVecesElCoeficiente
open Salidas (T iterar)
open Reinicios (peso)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite ancho)
open CodexBAvocetasLasFirmasNuevasQueResisten (Dificil testigo)
open CodexBAvocetasCuantasParejasHayEnLaLista (preguntas nuevas exacta)
open CodexBAvocetasLasListasQueSeCuentan (records pendientes cotas conserva)
open CodexBAvocetasLasDosContribucionesAUnPeso (pesados miembro)
open CodexBAvocetasCuantasPalabrasTienenCadaPeso (binomial)
open CodexBAvocetasElPrecioDeQuitarUnaFecha (proporcion)
open CodexBAvocetasElBinomialSeRecuperaConRecords (aproxima)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasMargenLogaritmicoParaLosRecords (gasto margen potencia vale coste)
open CodexBAvocetasElPrimerPesoQueCompensaLaAltura (umbral central ley suficiente piso techo posible positivo sube)
open CodexBAvocetasElCambioDeUnPisoAlSiguiente (igual uno crece tres varios)
open CodexBAvocetasUnaCotaExponencialParaLosRecords (crecen)
open CodexBAvocetasSinMargenDeAltura (factor alza minimo recorta mismo_piso)
open CodexBAvocetasLosDosPesosAnteriores (ancho_peso primero segundo)
open CodexBAvocetasLaColaDeLosPesosAltos (grupo altos alguno grupo_le altos_le)

theorem union_grupos (d : ℕ) : nuevas d⊆grupo d (umbral d-2) ∪ grupo d (umbral d-1) ∪ altos d := by
  rintro ⟨w,y⟩ h
  obtain ⟨i,f,_,_,t⟩ := testigo ((exacta ..).mp h)
  have a := ancho_peso t
  have v := ancho f
  have c := alguno f
  by_cases l : umbral d≤w
  · apply mem_union_right
    exact mem_biUnion.mpr ⟨w-umbral d,mem_range.mpr (by omega),
      by rw [Nat.add_sub_of_le l];exact c⟩
  apply mem_union_left
  rcases (by omega : w=umbral d-2 ∨ w=umbral d-1) with e|e
  · exact mem_union_left _ (by rw [←e]; exact c)
  exact mem_union_right _ (by rw [←e]; exact c)

theorem nueve (d : ℕ) : (nuevas d).card≤9*central d := by
  have b := (card_le_card (union_grupos d)).trans (card_union_le ..)
  have t := b.trans (Nat.add_le_add (card_union_le ..) (altos_le d))
  have v := (grupo_le ..).trans (primero d)
  have w := (grupo_le ..).trans (segundo d)
  omega

end CodexBAvocetasNueveVecesElCoeficiente
#print axioms CodexBAvocetasNueveVecesElCoeficiente.union_grupos
#print axioms CodexBAvocetasNueveVecesElCoeficiente.nueve
