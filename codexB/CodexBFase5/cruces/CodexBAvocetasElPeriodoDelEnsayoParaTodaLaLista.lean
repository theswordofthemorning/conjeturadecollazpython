import CodexBAvocetasReconocerUnaListaEntreDosExtremos

/- Codex B · R1568 · Avocetas. Por encima del paso seis elevado al lado del cuadro, la prueba de una lista se conserva al sumar cualquier múltiplo del paso. -/
namespace CodexBAvocetasElPeriodoDelEnsayoParaTodaLaLista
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

theorem grande (p : 0<H) : 1<paso H := by
  rw [seis]
  exact one_lt_pow₀ (by decide) p.ne'

theorem multiplo (p : 0<H) (n q : ℕ) : 3∣n+paso H*q ↔ 3∣n := by
  have h : 3∣paso H*q :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 p.ne') _) _
  exact (Nat.dvd_add_iff_left h).symm

theorem misma (p : 0<H) (l : paso H≤n) (q : ℕ) :
    Ensayo H (n+paso H*q) I ↔ Ensayo H n I := by
  unfold Ensayo Anclas
  rw [multiplo p]
  refine and_congr_right fun _=>?_
  constructor
  · intro a d u k v
    exact (a d u k v).trans (cara l u v q)
  intro a d u k v
  exact (a d u k v).trans (cara l u v q).symm

theorem repite_aqui (u : Cabe H I) (p : 0<H) (l : paso H≤n) :
    Fila n I ↔ Ensayo H n I := by
  constructor
  · exact fun a=>lee ((Nat.zero_lt_one.trans (grande p)).trans_le l) a H
  intro t
  refine ⟨paso H,Nat.zero_lt_one.trans (grande p),fun q=>?_⟩
  rw [add_comm]
  exact completa u ((misma p l q).mpr t)

end CodexBAvocetasElPeriodoDelEnsayoParaTodaLaLista
#print axioms CodexBAvocetasElPeriodoDelEnsayoParaTodaLaLista.grande
#print axioms CodexBAvocetasElPeriodoDelEnsayoParaTodaLaLista.multiplo
#print axioms CodexBAvocetasElPeriodoDelEnsayoParaTodaLaLista.misma
#print axioms CodexBAvocetasElPeriodoDelEnsayoParaTodaLaLista.repite_aqui
