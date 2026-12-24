import CodexBAvocetasUnSoloIndicePermiteDescartarLaCopia

/- Codex B · R1733 · Avocetas. Cada a posiciones reaparece el prefijo entero de largo d, y ninguna longitud de ventana menor que a garantiza otra copia. -/
namespace CodexBAvocetasElMenorPlazoParaEncontrarElPrefijoCompleto
open CodexBAvocetasDosFraccionesConsecutivas (Par paso)
open CodexBAvocetasUnCertificadoCortoParaCadaAltura (Cubre existe)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono minimo_le)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor inverso positiva multiplica rango suma)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (cambia llega diferente)
open CodexBAvocetasLaIdentidadQueControlaElTamanoDeLosDosPasos (producto primera segunda)
open CodexBAvocetasUnParFinitoDeFraccionesParaCualquierIntervalo (Ajuste)
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo Dentro Ancho)
open CodexBAvocetasQuePuedePasarAntesDeDarLosDosPasos (adelante)
open CodexBAvocetasElPrimerRegresoSeEligeEntreTresPlazos (Regreso espera regla)
open CodexBAvocetasCadaEsperaQueSeDaVuelveEnBloquesAcotados (Repite)
open CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza (techo)
open CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque (por_debajo exacto)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasCuandoSeRepiteTodoElPrincipioDeLaPalabraMinima (Copia subaditivo sin_aumento criterio)
open CodexBAvocetasElSiguientePasoQueCambiaLaFraccionInferior (Salto giro hay_salto)
open CodexBAvocetasLaFranjaParaCopiarUnPrefijo (corte ancho intervalo menor)
open CodexBAvocetasUnSoloIndicePermiteDescartarLaCopia (inicia pesos_anterior recorte rechaza)

theorem copia (h : Salto d a r b s) (i : ℕ) :
    Copia d i ↔ Dentro (corte a r b s) 1 i := by
  refine ⟨fun t=>⟨?_,(rango i).2⟩,inicia h⟩
  exact lt_of_not_ge fun g=>(rechaza h g).not_ge ((criterio ..).mp t _ h.cubre)

theorem plazo (h : Salto d a r b s) (B : ℕ) :
    (∀n,∃i,n≤ i ∧ i<n+B ∧ Copia d i) ↔ a≤B := by
  simp only [copia h,exacto (intervalo h.par) (ancho h.par),menor h]

theorem encuentra (h : Salto d a r b s) (n : ℕ) : ∃i,n≤ i ∧ i<n+a ∧ Copia d i :=
  (plazo h _).mpr le_rfl n

theorem caracter (h : Salto d a r b s) (v : Salto d e f g k) : a=e :=
  le_antisymm ((plazo h _).mp (encuentra v)) ((plazo v _).mp (encuentra h))

end CodexBAvocetasElMenorPlazoParaEncontrarElPrefijoCompleto
#print axioms CodexBAvocetasElMenorPlazoParaEncontrarElPrefijoCompleto.copia
#print axioms CodexBAvocetasElMenorPlazoParaEncontrarElPrefijoCompleto.plazo
#print axioms CodexBAvocetasElMenorPlazoParaEncontrarElPrefijoCompleto.encuentra
#print axioms CodexBAvocetasElMenorPlazoParaEncontrarElPrefijoCompleto.caracter
