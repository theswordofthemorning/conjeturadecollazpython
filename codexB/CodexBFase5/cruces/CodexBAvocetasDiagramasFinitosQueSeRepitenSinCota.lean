import CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo

/- Codex B · R1561 · Avocetas. Para cada m existe una progresión infinita con un único diagrama completo de reuniones mínimas que se repite en todos sus orígenes y necesita por lo menos m pares. -/
namespace CodexBAvocetasDiagramasFinitosQueSeRepitenSinCota
open Salidas (T iterar sumar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasUnaProgresionConTantasEsquinasComoSePida (Muchas progresion)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasLaMismaComparacionTrasElTraslado (equivale)
open CodexBAvocetasCincoNivelesDeMargen (ceros)
open CodexBAvocetasLasPrimerasImagenesMaximas (salida)
open CodexBAvocetasElCaminoImparQueVuelveAlPrimerPaso (largo menor)
open CodexBAvocetasUnaSubprogresionConLaMismaDivisibilidad (ajustada)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {P : Finset ℕ} {I J : Finset (ℕ × ℕ)}
open CodexBAvocetasDosTestigosQueCierranElDiagrama (basta)
open CodexBAvocetasLaHoraComunDelSocioEnElPrimerPaso (uniforme)
open CodexBAvocetasUnaProgresionEntreDosCotas (acotada)
open CodexBAvocetasLaTraslacionQueConservaTodasLasCitasAcotadas (completo)
open CodexBAvocetasTodosLosPlazosSeRepitenEnUnaSubfamilia (Iguales mismas repite)
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria cuenta)

theorem unica (l : Lista n I) (t : Lista n J) : I=J :=
  Subset.antisymm (necesaria l (sirve t)) (necesaria t (sirve l))

theorem grupo (m : ℕ) :
    ∃A>0,∃B>1,∃I : Finset (ℕ × ℕ),m≤I.card ∧ ∀q,
      Lista (A*q+B) I ∧ Decide (A*q+B) I ∧
      ∀J,Decide (A*q+B) J → I⊆J := by
  obtain ⟨A,t,B,b,u,h⟩ := repite m
  obtain ⟨I,l⟩ := hay_lista B
  refine ⟨A,t,B,b,I,cuenta u l,fun q=>?_⟩
  have v : Lista (A*q+B) I := fun d k=>(l d k).trans (h q d k).symm
  exact ⟨v,sirve v,fun _=>necesaria v⟩

theorem sin_cota (m L : ℕ) :
    ∃n>L,∀I,Decide n I → m<I.card := by
  obtain ⟨A,p,B,b,I,l,h⟩ := grupo (m+1)
  have t := Nat.le_mul_of_pos_left L p
  exact ⟨A*L+B,by omega,fun J a=>l.trans (card_le_card ((h L).2.2 J a))⟩

theorem no_catalogo (S : Finset (Finset (ℕ × ℕ))) (L : ℕ) :
    ∃n>L,∀I∈S,¬Decide n I := by
  obtain ⟨n,p,l⟩ := sin_cota (S.sup Finset.card) L
  exact ⟨n,p,fun I t a=>(l I a).not_ge (le_sup t)⟩

end CodexBAvocetasDiagramasFinitosQueSeRepitenSinCota
#print axioms CodexBAvocetasDiagramasFinitosQueSeRepitenSinCota.unica
#print axioms CodexBAvocetasDiagramasFinitosQueSeRepitenSinCota.grupo
#print axioms CodexBAvocetasDiagramasFinitosQueSeRepitenSinCota.sin_cota
#print axioms CodexBAvocetasDiagramasFinitosQueSeRepitenSinCota.no_catalogo
