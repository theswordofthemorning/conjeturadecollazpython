import CodexBAvocetasElPeriodoMinimoDeLosDosRelojes

/- Codex B · R1874 · Avocetas. Los dos primeros bits y los catorce tritos coinciden. Con tres pasos propios y veintidós del socio las respuestas difieren. -/
namespace CodexBAvocetasLasDosBasesQueSeSeparanAlPasoVeintidos
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa distinta)
open CodexBAvocetasElRitmoDeLasSegundasClases (uno no_juntas)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Gana Mejor decide_rectangulo)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Mismas)
open CodexBAvocetasDecidirTodasLasEsquinasConLasListasCortas (examina primera)
open CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos (cupo)
open CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible (vuelta todo)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (Base)
open CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo (Repite Desde)
open CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores (Comun comun pasa posee forzoso)
open CodexBAvocetasCuandoLaUltimaFechaPuedeSerUnDescenso (mejor_cero baja sin_pausa)
open CodexBAvocetasElPeriodoMinimoDeLosDosRelojes (binario)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {F : ℕ → Prop}

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1400000 in
theorem positiva : Cita 3695175 3 22 := by
  exact ⟨3645439,by decide,by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1800000 in
theorem negativa : ¬Dentro 22827051 3 22 := by
  rw [←primera]
  decide +kernel

set_option maxRecDepth 32768 in
theorem testigo : Gana 3695175 3 22 ∧ ¬Gana 22827051 3 22 := by
  have h : borde 22<3695175 := by decide +kernel
  rw [←decide_rectangulo h (by decide) le_rfl,
    ←decide_rectangulo (h.trans (by decide : 3695175<22827051)) (by decide) le_rfl]
  exact ⟨⟨3,le_rfl,22,le_rfl,positiva⟩,negativa⟩

theorem tercero : cupo 22=14 ∧ 3695175+3^14*4=22827051 := by
  decide +kernel

end CodexBAvocetasLasDosBasesQueSeSeparanAlPasoVeintidos
#print axioms CodexBAvocetasLasDosBasesQueSeSeparanAlPasoVeintidos.positiva
#print axioms CodexBAvocetasLasDosBasesQueSeSeparanAlPasoVeintidos.negativa
#print axioms CodexBAvocetasLasDosBasesQueSeSeparanAlPasoVeintidos.testigo
#print axioms CodexBAvocetasLasDosBasesQueSeSeparanAlPasoVeintidos.tercero
