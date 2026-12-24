import CodexBAvocetasDosExtremosDeUnaListaQueSeRepite

/- Codex B · R1567 · Avocetas. El cuadro finito reconoce exactamente la lista completa cuando caben en él los dos extremos requeridos por una progresión. -/
namespace CodexBAvocetasReconocerUnaListaEntreDosExtremos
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
open CodexBAvocetasDosExtremosDeUnaListaQueSeRepite (Anclas Fila exige)

def Cabe (H : ℕ) (I : Finset (ℕ × ℕ)) :=
  ∀t∈I,t.1≤H ∧ t.2≤H

def Cuadro (H n : ℕ) (I : Finset (ℕ × ℕ)) :=
  ∀d≤H,∀k≤H,(d,k)∈I ↔ Esquina n d k

def Ensayo (H n : ℕ) (I : Finset (ℕ × ℕ)) :=
  Anclas n I ∧ Cuadro H n I

theorem cierra (u : Cabe H I) (t : Ensayo H n I) : Termina n H := by
  obtain ⟨⟨⟨D,e⟩,s⟩,v⟩ := t
  have f (d k : ℕ) (a : (d,k)∈I) : Cita n d k :=
    ((v d (u _ a).1 k (u _ a).2).mp a).1
  intro d k l
  have b : d≤D := le_of_not_gt fun h=>
    h.ne (l.2 D h.le 0 (Nat.zero_le _) (f _ _ e)).1
  have g (i j : ℕ) (a : (i,j)∈I) (q : i≤d) : k≤H :=
    (show k≤j from le_of_not_gt fun h=>
      h.ne (l.2 i q j h.le (f _ _ a)).2).trans (u _ a).2
  refine ⟨b.trans (u _ e).1,?_⟩
  rcases s with ⟨j,a⟩|⟨h,j,a⟩
  · exact g 0 j a (Nat.zero_le _)
  exact g 1 j a (Nat.pos_of_ne_zero fun z=>no_cero (k:=k) h (z ▸ l.1))

theorem completa (u : Cabe H I) (t : Ensayo H n I) : Lista n I := by
  intro d k
  constructor
  · exact fun a=>(t.2 d (u _ a).1 k (u _ a).2).mp a
  intro a
  have g := cierra u t d k a
  exact (t.2 d g.1 k g.2).mpr a

theorem lee (p : 0<n) (t : Fila n I) (H : ℕ) : Ensayo H n I := by
  have a := exige p t
  obtain ⟨A,_,l⟩ := t
  have v : Lista n I := by simpa using l 0
  exact ⟨a,fun d _ k _=>v d k⟩

end CodexBAvocetasReconocerUnaListaEntreDosExtremos
#print axioms CodexBAvocetasReconocerUnaListaEntreDosExtremos.cierra
#print axioms CodexBAvocetasReconocerUnaListaEntreDosExtremos.completa
#print axioms CodexBAvocetasReconocerUnaListaEntreDosExtremos.lee
