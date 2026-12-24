import CodexBAvocetasUnaSolaCopiaPermiteDecidirLaRepeticion

/- Codex B · R1570 · Avocetas. Para un origen mayor que uno basta comparar su cuadro con el primer traslado, incluyendo los dos extremos necesarios. -/
namespace CodexBAvocetasLaPruebaFinitaDeCualquierOrigen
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
open CodexBAvocetasUnaSolaCopiaPermiteDecidirLaRepeticion (Repite Ventana decide_fila)

theorem salta (t : Fila n I) (p : 0<H) :
    Ensayo H (n+paso H) I := by
  obtain ⟨A,h,l⟩ := t
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤A from h)
  have g : paso H≤(1+a)*paso H+n :=
    (Nat.le_mul_of_pos_left _ h).trans (Nat.le_add_right ..)
  have v : Fila ((1+a)*paso H+n) I := by
    refine ⟨_,h,fun q=>?_⟩
    rw [←add_assoc,←mul_add]
    exact l _
  have f := lee ((Nat.zero_lt_one.trans (grande p)).trans_le g) v H
  apply (misma p (Nat.le_add_left ..) a).mp
  rwa [show n+paso H+paso H*a=(1+a)*paso H+n by ring]

theorem cualquier_origen (u : Cabe H I) (p : 0<H) (h : 0<n) :
    Fila n I ↔ Ensayo H n I ∧ Ensayo H (n+paso H) I := by
  constructor
  · exact fun t=>⟨lee h t H,salta t p⟩
  rintro ⟨t,v⟩
  refine ⟨paso H,Nat.zero_lt_one.trans (grande p),fun q=>?_⟩
  cases q with
  | zero => simpa using completa u t
  | succ q =>
    rw [Nat.mul_succ,show paso H*q+paso H+n=n+paso H+paso H*q by ring]
    exact completa u ((misma p (Nat.le_add_left ..) q).mpr v)

end CodexBAvocetasLaPruebaFinitaDeCualquierOrigen
#print axioms CodexBAvocetasLaPruebaFinitaDeCualquierOrigen.salta
#print axioms CodexBAvocetasLaPruebaFinitaDeCualquierOrigen.cualquier_origen
