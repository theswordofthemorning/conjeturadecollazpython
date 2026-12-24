import CodexBAvocetasCuandoSeRepiteTodoElPrincipioDeLaPalabraMinima

/- Codex B · R1730 · Avocetas. Para cada largo positivo se llega al siguiente cambio de lado inferior tras un número finito de pasos de la mediante. -/
namespace CodexBAvocetasElSiguientePasoQueCambiaLaFraccionInferior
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

structure Salto (d a r b s : ℕ) : Prop where
  par : Par a r b s
  orden : b<a
  cubre : a-b≤d
  corta : d<a

theorem mueve (h : Par a r b s) (e : inverso b s<factor a r^n) :
    ∃u v j k,Par u v j k ∧ u=a+j ∧ b≤j := by
  induction n generalizing b s with
  | zero =>
    rw [pow_zero] at e
    exact ((multiplica h).2.not_gt e).elim
  | succ n ih =>
    rcases paso h with t|t
    · exact ⟨_,_,_,_,t,rfl,le_rfl⟩
    have y : inverso (a+b) (r+s)<factor a r^n := by
      apply lt_of_mul_lt_mul_left _ (positiva a r).le
      rw [segunda,←pow_succ']
      exact e
    obtain ⟨u,v,j,k,l,q,p⟩ := ih t y
    exact ⟨u,v,j,k,l,q,by omega⟩

theorem giro (h : Par a r b s) : ∃u v j k,Par u v j k ∧ u=a+j ∧ b≤j := by
  obtain ⟨n,g⟩ := pow_unbounded_of_one_lt (inverso b s) (multiplica h).1
  exact mueve h g

theorem hay_salto (l : 0<d) : ∃a r b s,Salto d a r b s := by
  obtain ⟨a,r,b,s,h,p,_,q⟩ := existe l
  obtain ⟨u,v,j,k,t,g,e⟩ := giro h
  have y := h.izquierda
  exact ⟨u,v,j,k,t,by omega,by omega,by omega⟩

end CodexBAvocetasElSiguientePasoQueCambiaLaFraccionInferior
#print axioms CodexBAvocetasElSiguientePasoQueCambiaLaFraccionInferior.mueve
#print axioms CodexBAvocetasElSiguientePasoQueCambiaLaFraccionInferior.giro
#print axioms CodexBAvocetasElSiguientePasoQueCambiaLaFraccionInferior.hay_salto
