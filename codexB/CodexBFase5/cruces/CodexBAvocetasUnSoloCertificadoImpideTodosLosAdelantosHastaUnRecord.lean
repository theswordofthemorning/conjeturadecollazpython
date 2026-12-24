import CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos

/- Codex B · R1901 · Avocetas. Un extremo sin rival hasta D menos dos, con D una fecha récord, impide los adelantos y los empates ganadores en todas las guías de largo hasta D. -/
namespace CodexBAvocetasUnSoloCertificadoImpideTodosLosAdelantosHastaUnRecord
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasDosFraccionesConsecutivas (Par)
open CodexBAvocetasRestarLosDosExtremos (resta_der)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa bit distinta)
open CodexBAvocetasElRitmoDeLasSegundasClases (no_juntas separadas)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase veces positiva)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen (Seguro anterior hasta_aqui completo)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza fijo)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (Extremo)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura Atajo)
open CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa (Record Guia extremo)
open CodexBAvocetasLlevarUnaReunionHastaLaProximaFaseRecord (mayor propaga)
open CodexBAvocetasUnAdelantoDeLaGuiaValeParaTodasSusCopias (al_menos guias)
open CodexBAvocetasElAtajoEquivaleAGanarAntesEnLaGuia (arriba)
open CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj (igualdad)
open CodexBAvocetasLaHipotesisDeRhinParaElCorte (Rhin)
open CodexBAvocetasMedirUnaPerdidaPorElInteriorYPorElUltimoPaso (franja)
open CodexBAvocetasLosDosQuintosDecidenElSegundoDesvio (respuesta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {α β γ θ ω : ℚ}
open CodexBAvocetasElExtremoDeLaDerechaEsUnaFaseRecord (superior separa domina record)
open CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos (corta firme dos sin_rhin con_rhin)

theorem congela (p : Dura (D-2)) (u : Record (D-1) D)
    (l : d≤D) (h : Ras d n) : ¬Busca n d d := by
  intro t
  obtain ⟨k,a,x,m⟩ := existe_inicial t
  rcases a.eq_or_lt with rfl|b
  · exact igualdad h m
  obtain ⟨_,q⟩ := al_menos h m b
  obtain ⟨y,_,v⟩ := CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo.existe D
  have z := (guias h v l b.le).mp (show Busca n d k from ⟨k,le_rfl,x,m.1⟩)
  have w := propaga z (D-d)
  rw [Nat.add_sub_of_le l] at w
  have e : Extremo (D-1) (iterar D y) := extremo (by omega) u (fun i _=>v _ (by omega))
  obtain ⟨j,r,f⟩ := arriba v (by omega) w
  have g : Extremo (D-2+1) (iterar D y) := by rw [show D-2+1=D-1 by omega];exact e
  exact p _ g ⟨j,by omega,f⟩

theorem fija (p : Dura H) (b : D-2≤H) (u : Record (D-1) D) (l : d≤D)
    (h : Ras d n) (s : Seguro n d) : ¬Realiza n d d := by
  rw [fijo (s n le_rfl) le_rfl le_rfl (Or.inl (firme h))]
  exact congela (CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa.baja p b) u l h

theorem impide (p : Dura H) (b : D-2≤H) (u : Record (D-1) D) (l : d≤D)
    (t : d≤301993) (a : 1<n) (h : Ras d n) (v : k≤d) : ¬Cita n d k :=
  fun r=>fija p b u l h (sin_rhin a h t) ⟨k,v,r⟩

end CodexBAvocetasUnSoloCertificadoImpideTodosLosAdelantosHastaUnRecord
#print axioms CodexBAvocetasUnSoloCertificadoImpideTodosLosAdelantosHastaUnRecord.congela
#print axioms CodexBAvocetasUnSoloCertificadoImpideTodosLosAdelantosHastaUnRecord.fija
#print axioms CodexBAvocetasUnSoloCertificadoImpideTodosLosAdelantosHastaUnRecord.impide
