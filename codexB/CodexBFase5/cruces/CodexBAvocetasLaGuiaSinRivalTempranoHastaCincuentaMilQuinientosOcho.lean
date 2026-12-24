import CodexBAvocetasUnSoloCertificadoImpideTodosLosAdelantosHastaUnRecord

/- Codex B · R1902 · Avocetas. Un certificado inverso de 50506 pasos basta para excluir cualquier socio con reloj a lo sumo igual al propio en toda guía hasta 50508. Se certifica también el salto a 176251. -/
namespace CodexBAvocetasLaGuiaSinRivalTempranoHastaCincuentaMilQuinientosOcho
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
open CodexBAvocetasUnSoloCertificadoImpideTodosLosAdelantosHastaUnRecord (congela fija impide)

theorem par_corto : Par 125743 79335 50508 31867 := by
  constructor <;> decide +kernel

theorem par_largo : Par 125743 79335 176251 111202 := by
  constructor <;> decide +kernel

theorem fase_corta : Record (50508-1) 50508 := record par_corto

theorem fase_larga : Record (176251-1) 176251 := record par_largo

theorem hasta_cincuenta (p : Dura 50506) (l : d≤50508)
    (a : 1<n) (h : Ras d n) (v : k≤d) : ¬Cita n d k :=
  impide p le_rfl fase_corta l (by omega) a h v

theorem hasta_ciento (p : Dura 176249) (l : d≤176251)
    (a : 1<n) (h : Ras d n) (v : k≤d) : ¬Cita n d k :=
  impide p le_rfl fase_larga l (by omega) a h v

end CodexBAvocetasLaGuiaSinRivalTempranoHastaCincuentaMilQuinientosOcho
#print axioms CodexBAvocetasLaGuiaSinRivalTempranoHastaCincuentaMilQuinientosOcho.par_corto
#print axioms CodexBAvocetasLaGuiaSinRivalTempranoHastaCincuentaMilQuinientosOcho.par_largo
#print axioms CodexBAvocetasLaGuiaSinRivalTempranoHastaCincuentaMilQuinientosOcho.fase_corta
#print axioms CodexBAvocetasLaGuiaSinRivalTempranoHastaCincuentaMilQuinientosOcho.fase_larga
#print axioms CodexBAvocetasLaGuiaSinRivalTempranoHastaCincuentaMilQuinientosOcho.hasta_cincuenta
#print axioms CodexBAvocetasLaGuiaSinRivalTempranoHastaCincuentaMilQuinientosOcho.hasta_ciento
