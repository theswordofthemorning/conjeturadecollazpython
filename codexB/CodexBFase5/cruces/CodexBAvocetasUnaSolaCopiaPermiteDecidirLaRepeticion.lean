import CodexBAvocetasElPeriodoDelEnsayoParaTodaLaLista

/- Codex B · R1569 · Avocetas. Una lista se repite en una progresión si y sólo si pasa la prueba en el segundo bloque del período. -/
namespace CodexBAvocetasUnaSolaCopiaPermiteDecidirLaRepeticion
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
open CodexBAvocetasReconocerUnaListaEntreDosExtremos (Cabe Cuadro Ensayo cierra completa lee)
open CodexBAvocetasElPeriodoDelEnsayoParaTodaLaLista (grande misma repite_aqui)

def Repite (I : Finset (ℕ × ℕ)) := ∃n>1,Fila n I
def Ventana (H : ℕ) (I : Finset (ℕ × ℕ)) :=
  ∃r<paso H,Ensayo H (paso H+r) I

theorem cola (t : Fila n I) (L : ℕ) : ∃m≥L,Fila m I := by
  obtain ⟨A,p,l⟩ := t
  have h := Nat.le_mul_of_pos_left L p
  refine ⟨A*L+n,by omega,A,p,fun q=>?_⟩
  rw [←add_assoc,←mul_add]
  exact l _

theorem baja (p : 0<H) (h : paso H≤n) (t : Ensayo H n I) : Ventana H I := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h
  have a : 0<paso H := Nat.zero_lt_one.trans (grande p)
  refine ⟨x%paso H,Nat.mod_lt _ a,?_⟩
  apply (misma p (Nat.le_add_right ..) (x/paso H)).mp
  rw [add_assoc,Nat.mod_add_div]
  exact t

theorem decide_fila (u : Cabe H I) (p : 0<H) : Repite I ↔ Ventana H I := by
  constructor
  · rintro ⟨n,_,a⟩
    obtain ⟨m,h,t⟩ := cola a (paso H)
    exact baja p h ((repite_aqui u p h).mp t)
  rintro ⟨r,_,t⟩
  have h := Nat.le_add_right (paso H) r
  exact ⟨_,(grande p).trans_le h,(repite_aqui u p h).mpr t⟩

end CodexBAvocetasUnaSolaCopiaPermiteDecidirLaRepeticion
#print axioms CodexBAvocetasUnaSolaCopiaPermiteDecidirLaRepeticion.cola
#print axioms CodexBAvocetasUnaSolaCopiaPermiteDecidirLaRepeticion.baja
#print axioms CodexBAvocetasUnaSolaCopiaPermiteDecidirLaRepeticion.decide_fila
