import CodexBAvocetasElSocioQueEncuentraAlOrigenSinSalir

/- Codex B · R1566 · Avocetas. Una lista repetida en una progresión completa contiene la fecha cero del socio y comienza en la fecha cero del origen o en la uno si sólo hay múltiplos de tres. -/
namespace CodexBAvocetasDosExtremosDeUnaListaQueSeRepite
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
open Reinicios (peso alzar)
open CodexBAvocetasLasPrimerasImagenesMaximas (maximo)
open CodexBAvocetasDosTestigosQueCierranElDiagrama (no_cero)
open CodexBAvocetasLaTraslacionQueConservaTodasLasCitasAcotadas (cara)
open CodexBPasoTernario (ajusta)
open CodexBAvocetasPrepararUnaProgresionDeRivales (separa unidad)
open CodexBAvocetasUnaSubprogresionConLaMismaDivisibilidad (cancela)
open CodexBAvocetasLaParteImparYUnaDivisionElegida (divide impar regula)
open CodexBAvocetasUnaBajadaDentroDeCualquierProgresion (dentro)
open CodexBAvocetasAjustarElOrigenLibreDeTres (ajustada_cero)
open CodexBAvocetasElSocioQueEncuentraAlOrigenSinSalir (cero)
open CodexBAvocetasElDescensoYLaHoraDelPrimerSocio (eje)

def Anclas (n : ℕ) (I : Finset (ℕ × ℕ)) :=
  (∃D,(D,0)∈I) ∧ ((∃k,(0,k)∈I) ∨ (3∣n ∧ ∃k,(1,k)∈I))

def Fila (n : ℕ) (I : Finset (ℕ × ℕ)) :=
  ∃A>0,∀q,Lista (A*q+n) I

theorem derecha (p : 0<n) (t : Fila n I) : ∃D,(D,0)∈I := by
  obtain ⟨A,h,l⟩ := t
  obtain ⟨C,_,b,D,u⟩ := dentro h p
  obtain ⟨d,_,k,v,a⟩ := inferior (eje.mpr (u 0))
  exact ⟨d,(l (C*0+b) d 0).mpr (by rwa [show k=0 by omega] at a)⟩

theorem izquierda (t : Fila n I) (a : ¬3∣n) : ∃k,(0,k)∈I := by
  obtain ⟨A,h,l⟩ := t
  obtain ⟨C,_,b,k,u⟩ := cero h a
  obtain ⟨d,v,j,_,w⟩ := inferior (u 0)
  exact ⟨j,(l (C*0+b) 0 j).mpr (by rwa [show d=0 by omega] at w)⟩

theorem primera (t : Fila n I) : (∃k,(0,k)∈I) ∨ (∃k,(1,k)∈I) := by
  obtain ⟨A,h,l⟩ := t
  obtain ⟨C,_,b,_,K,u⟩ := uniforme h n
  obtain ⟨k,_,z⟩ := u 0
  obtain ⟨d,v,j,_,w⟩ := inferior z
  have f := (l (C*0+b) d j).mpr w
  rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
  · exact .inl ⟨_,f⟩
  exact .inr ⟨_,f⟩

theorem exige (p : 0<n) (t : Fila n I) : Anclas n I := by
  refine ⟨derecha p t,?_⟩
  by_cases a : 3∣n
  · exact (primera t).imp_right (fun b=>⟨a,b⟩)
  exact .inl (izquierda t a)

end CodexBAvocetasDosExtremosDeUnaListaQueSeRepite
#print axioms CodexBAvocetasDosExtremosDeUnaListaQueSeRepite.derecha
#print axioms CodexBAvocetasDosExtremosDeUnaListaQueSeRepite.izquierda
#print axioms CodexBAvocetasDosExtremosDeUnaListaQueSeRepite.primera
#print axioms CodexBAvocetasDosExtremosDeUnaListaQueSeRepite.exige
