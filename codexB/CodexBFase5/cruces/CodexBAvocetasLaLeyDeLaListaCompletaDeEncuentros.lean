import CodexBAvocetasUnaTablaPeriodicaParaLasDosFechas

/- Codex B · R1580 · Avocetas. Existe una ley uniforme para todas las preguntas sobre las listas completas y una aproximación periódica de precisión arbitraria. -/
namespace CodexBAvocetasLaLeyDeLaListaCompletaDeEncuentros
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElErrorDeLosPrimerosBits (diferencia)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta (riesgos)
open CodexBAvocetasDosSumandosParaLaImagen (pesadas)
open CodexBAvocetasCuantasSalidasPuedeTenerUnPiso (muchas)
open CodexBAvocetasUnCortePosteriorQueSirveSiempre (plazo)
open CodexBAvocetasMenosDeLaMitadEnLaImagenPosterior (cotas)
open CodexBAvocetasUnCorteExplicitoParaCualquierPrecision (corte cota)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasUnaTablaPeriodicaParaTodosLosTiempos (escala minimo alto alcanza)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasElDescensoYLaHoraDelPrimerSocio (cubre eje)
open CodexBAvocetasLaTraslacionQueConservaTodasLasCitasAcotadas (cara)
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {P : Finset ℕ} {I J : Finset (ℕ × ℕ)}
open CodexBAvocetasElPesoNecesarioParaSeguirArriba (pesados fuera)
open CodexBAvocetasLosPesosGrandesEnUnIntervaloCualquiera (escasos)
open CodexBAvocetasUnSoloConjuntoDeExcepcionesParaLosDosRelojes (malos cuantos buenos)
open CodexBAvocetasDiagramasFinitosQueSeRepitenSinCota (unica)
open CodexBAvocetasLaListaCompletaYElCuadroCalculable (lista exacta igual cuadro contiene completa traslada)
open Filter Topology
open CodexBPeriodicas (cuenta)
open CodexBDatosPeriodicos (Tabla dif Ajuste Aproximable)
open CodexBMediaComun (media)
open CodexBDatosEnFilas (recta conjunto)
open CodexBLeyDeUnaTabla (freq dato)
open CodexBLeyUniformeDatos (Ley existe margen unidad absoluta)
open scoped Classical
variable {δ : (Finset (ℕ × ℕ) → Prop) → ℝ} {ε μ : ℝ}
open CodexBAvocetasUnaTablaPeriodicaParaLasDosFechas (periodo limite tabla modulo positiva acierta precisa)

theorem ajuste (B : ℕ) : Ajuste lista (tabla B) ((1/2:ℝ)^B) := by
  refine (eventually_ge_atTop (limite B)).mono (fun N t=>?_)
  have q : (2:ℝ)^B*cuenta (dif lista (tabla B)) N≤N := by exact_mod_cast precisa t
  rw [div_pow,one_pow,one_div,←div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
  exact q

theorem aproxima : Aproximable lista := by
  intro ε e
  obtain ⟨B,t⟩ := exists_pow_lt_of_lt_one e (show (1/2:ℝ)<1 by norm_num)
  refine ⟨periodo B,tabla B,positiva B,modulo B,?_⟩
  exact (ajuste B).mono (fun N u=>u.trans (mul_le_mul_of_nonneg_right t.le (Nat.cast_nonneg N)))

theorem ley : ∃δ,Ley lista δ := existe aproxima

theorem uniforme (h : Ley lista δ) (e : 0<ε) :
    ∀ᶠ N in atTop,∀A,|freq lista A N-δ A|<ε :=
  absoluta aproxima h e

theorem error (h : Ley lista δ) (B : ℕ) (A : Finset (ℕ × ℕ) → Prop) :
    |δ A-freq (tabla (B+1)) A (periodo (B+1))|≤(1/2:ℝ)^B := by
  have u := margen (positiva (B+1)) (modulo (B+1)) (by positivity) (ajuste (B+1)) h A
  rw [pow_succ] at u
  linarith only [u]

end CodexBAvocetasLaLeyDeLaListaCompletaDeEncuentros
#print axioms CodexBAvocetasLaLeyDeLaListaCompletaDeEncuentros.ajuste
#print axioms CodexBAvocetasLaLeyDeLaListaCompletaDeEncuentros.aproxima
#print axioms CodexBAvocetasLaLeyDeLaListaCompletaDeEncuentros.ley
#print axioms CodexBAvocetasLaLeyDeLaListaCompletaDeEncuentros.uniforme
#print axioms CodexBAvocetasLaLeyDeLaListaCompletaDeEncuentros.error
