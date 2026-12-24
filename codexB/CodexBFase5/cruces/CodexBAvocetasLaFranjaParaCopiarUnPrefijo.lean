import CodexBAvocetasElSiguientePasoQueCambiaLaFraccionInferior

/- Codex B · R1731 · Avocetas. El inverso del producto de las dos razones proporciona el corte de la franja. Su plazo óptimo coincide con el nuevo denominador inferior. -/
namespace CodexBAvocetasLaFranjaParaCopiarUnPrefijo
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

def corte (a r b s : ℕ) : ℚ := 1/(factor a r*inverso b s)

theorem intervalo (h : Par a r b s) : Intervalo (corte a r b s) 1 := by
  obtain ⟨p,q⟩ := multiplica h
  have x : 1<factor a r*inverso b s := p.trans_le (le_mul_of_one_le_right (positiva a r).le q.le)
  have t : factor a r*inverso b s≤3 := by
    rw [←producto h]
    exact mul_le_mul (by simpa using pow_le_pow_right₀ p.le (show 1≤b from h.derecha))
      (by simpa using pow_le_pow_right₀ q.le (show 1≤a from h.izquierda))
      (zero_le_one.trans q.le) (pow_nonneg (positiva a r).le _)
  unfold Intervalo corte
  exact ⟨one_div_le_one_div_of_le (zero_lt_one.trans x) t,(div_lt_iff₀ (zero_lt_one.trans x)).mpr (by rwa [one_mul]),le_rfl⟩

theorem ancho (h : Par a r b s) : Ancho (corte a r b s) 1 a r b s := by
  obtain ⟨p,q⟩ := multiplica h
  unfold Ancho corte
  rw [one_div_one_div]
  exact ⟨h,lt_mul_of_one_lt_right (positiva a r) q,
    lt_mul_of_one_lt_left (zero_lt_one.trans q) p,le_rfl⟩

theorem menor (h : Salto d a r b s) : techo (corte a r b s) 1 a r b s=a := by
  rw [techo,corte,one_div_one_div,ite_eq_right (lt_irrefl _),max_eq_left h.orden.le]

end CodexBAvocetasLaFranjaParaCopiarUnPrefijo
#print axioms CodexBAvocetasLaFranjaParaCopiarUnPrefijo.intervalo
#print axioms CodexBAvocetasLaFranjaParaCopiarUnPrefijo.ancho
#print axioms CodexBAvocetasLaFranjaParaCopiarUnPrefijo.menor
