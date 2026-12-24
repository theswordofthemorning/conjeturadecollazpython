import CodexBAvocetasElMenorPlazoParaEncontrarElPrefijoCompleto

/- Codex B · R1734 · Avocetas. El regreso del prefijo completo se decide con una comparación racional y las dos esperas se vuelven a producir a intervalos acotados. -/
namespace CodexBAvocetasDosPlazosParaVolverACopiarTodaLaPalabra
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
open CodexBAvocetasElMenorPlazoParaEncontrarElPrefijoCompleto (copia plazo encuentra)

theorem dos (h : Salto d a r b s) (i : ℕ) :
    espera (corte a r b s) 1 a r b s i=if fase i*factor a r≤1 then a else b := by
  rw [espera]
  by_cases e : fase i*factor a r≤1
  · rw [ite_eq_left e,ite_eq_left e]
  have v : corte a r b s*inverso b s=1/factor a r := by
    rw [corte,←div_div,div_mul_cancel₀ _ (show inverso b s≠0 from (zero_lt_one.trans (multiplica h.par).2).ne')]
  have t := (div_lt_iff₀ (positiva a r)).mpr (lt_of_not_ge e)
  rw [ite_eq_right e,ite_eq_right e,v,ite_eq_left t]

theorem proxima (h : Salto d a r b s) (t : Copia d i) :
    let j := if fase i*factor a r≤1 then a else b
    0<j ∧ Copia d (i+j) ∧ ∀k,0<k → k<j → ¬Copia d (i+k) := by
  have f := regla (intervalo h.par) (ancho h.par) ((copia h i).mp t)
  rw [dos h] at f
  exact ⟨f.1,(copia h _).mpr f.2.1,fun k p q u=>f.2.2 k p q ((copia h _).mp u)⟩

def Ambas (d j : ℕ) := ∃D>0,∀n,∃i,n≤ i ∧ i<n+D ∧ Copia d i ∧
  Copia d (i+j) ∧ ∀k,0<k → k<j → ¬Copia d (i+k)

theorem frecuente (h : Salto d a r b s) (e : Repite (corte a r b s) 1 j) : Ambas d j := by
  obtain ⟨u,p,q⟩ := e
  refine ⟨u,p,fun n=>?_⟩
  obtain ⟨i,v,w,t,_,c,f⟩ := q n
  exact ⟨i,v,w,(copia h i).mpr t,(copia h _).mpr c,fun k l r g=>f k l r ((copia h _).mp g)⟩

theorem esperas (h : Salto d a r b s) : Ambas d a ∧ Ambas d b :=
  ⟨frecuente h (CodexBAvocetasCadaEsperaQueSeDaVuelveEnBloquesAcotados.primera (intervalo h.par) (ancho h.par)),
    frecuente h (CodexBAvocetasCadaEsperaQueSeDaVuelveEnBloquesAcotados.ultima (intervalo h.par) (ancho h.par))⟩

end CodexBAvocetasDosPlazosParaVolverACopiarTodaLaPalabra
#print axioms CodexBAvocetasDosPlazosParaVolverACopiarTodaLaPalabra.dos
#print axioms CodexBAvocetasDosPlazosParaVolverACopiarTodaLaPalabra.proxima
#print axioms CodexBAvocetasDosPlazosParaVolverACopiarTodaLaPalabra.frecuente
#print axioms CodexBAvocetasDosPlazosParaVolverACopiarTodaLaPalabra.esperas
