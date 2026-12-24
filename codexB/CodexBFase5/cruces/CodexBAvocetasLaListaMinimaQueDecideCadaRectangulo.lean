import CodexBAvocetasTodosLosPlazosSeRepitenEnUnaSubfamilia

/- Codex B · R1560 · Avocetas. Las esquinas son la única lista mínima de pares que decide todas las preguntas rectangulares de un origen, incluso si se admite cualquier lista de pares naturales. -/
namespace CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo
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

def Decide (n : ℕ) (I : Finset (ℕ × ℕ)) :=
  ∀D K,Dentro n D K ↔ ∃t∈I,t.1≤D ∧ t.2≤K

def Lista (n : ℕ) (I : Finset (ℕ × ℕ)) :=
  ∀d k,(d,k)∈I ↔ Esquina n d k

theorem hay_lista (n : ℕ) : ∃I,Lista n I := by
  classical
  obtain ⟨H,t⟩ := hay n
  refine ⟨((range (H+1)) ×ˢ (range (H+1))).filter (fun q=>Esquina n q.1 q.2),?_⟩
  intro d k
  rw [mem_filter,mem_product,mem_range,mem_range]
  exact ⟨And.right,fun h=>⟨⟨Nat.lt_succ_of_le (t d k h).1,Nat.lt_succ_of_le (t d k h).2⟩,h⟩⟩

theorem sirve (a : Lista n I) : Decide n I := by
  intro D K
  rw [por_esquinas]
  constructor
  · rintro ⟨d,u,k,v,t⟩
    exact ⟨(d,k),(a _ _).mpr t,u,v⟩
  rintro ⟨⟨d,k⟩,t,l,w⟩
  exact ⟨d,l,k,w,(a _ _).mp t⟩

theorem necesaria (a : Lista n I) (v : Decide n J) : I⊆J := by
  rintro ⟨d,k⟩ u
  have h := (a _ _).mp u
  obtain ⟨⟨i,j⟩,p,r,s⟩ := (v d k).mp ⟨d,le_rfl,k,le_rfl,h.1⟩
  obtain ⟨x,l,y,b,w⟩ := (v i j).mpr ⟨(i,j),p,le_rfl,le_rfl⟩
  obtain ⟨c,e⟩ := h.2 x (l.trans r) y (b.trans s) w
  change i≤d at r
  change j≤k at s
  rw [show d=i by omega,show k=j by omega]
  exact p

theorem cuenta (a : Muchas n m) (v : Lista n I) : m≤I.card := by
  obtain ⟨P,rfl,t⟩ := a
  have b : P⊆I.image Prod.fst := by
    intro d l
    obtain ⟨k,w⟩ := t d l
    exact mem_image.mpr ⟨(d,k),(v d k).mpr w,rfl⟩
  exact (card_le_card b).trans card_image_le

end CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo
#print axioms CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo.hay_lista
#print axioms CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo.sirve
#print axioms CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo.necesaria
#print axioms CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo.cuenta
