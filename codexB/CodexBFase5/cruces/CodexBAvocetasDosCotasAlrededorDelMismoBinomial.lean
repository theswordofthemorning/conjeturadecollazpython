import CodexBAvocetasSumaDeLosCoeficientesCriticos

/- Codex B · R1322 · Avocetas. Las preguntas, las pendientes y los récords tienen la misma escala exponencial. -/
namespace CodexBAvocetasDosCotasAlrededorDelMismoBinomial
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
open CodexBAvocetasNueveVecesElCoeficiente (nueve)
open CodexBAvocetasSumaDeLosCoeficientesCriticos (todos)

theorem arriba (d : ℕ) : (preguntas d).card≤45*central d := by
  have v : ∀m∈range (d+1),(nuevas m).card≤9*central m := fun m _=>nueve m
  have b : (preguntas d).card≤∑m∈range (d+1),9*central m :=
    card_biUnion_le.trans (sum_le_sum v)
  rw [←Finset.mul_sum] at b
  have t := todos d
  omega

theorem ambas (l : 4≤d) :
    central d≤factor d*(records d).card ∧
    (records d).card≤(pendientes d).card ∧
    (pendientes d).card≤(preguntas d).card ∧
    (preguntas d).card≤45*central d :=
  ⟨mismo_piso l,(cotas d).1,(cotas d).2.1,arriba d⟩

theorem razon (l : 4≤d) :
    (preguntas d).card≤45*factor d*(records d).card := by
  rw [mul_assoc]
  exact (arriba d).trans (Nat.mul_le_mul_left _ (mismo_piso l))

end CodexBAvocetasDosCotasAlrededorDelMismoBinomial
#print axioms CodexBAvocetasDosCotasAlrededorDelMismoBinomial.arriba
#print axioms CodexBAvocetasDosCotasAlrededorDelMismoBinomial.ambas
#print axioms CodexBAvocetasDosCotasAlrededorDelMismoBinomial.razon
