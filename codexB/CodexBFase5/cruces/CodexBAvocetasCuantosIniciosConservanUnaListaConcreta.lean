import CodexBAvocetasLaListaSeRepiteDuranteTodosLosSaltos

/- Codex B · R1588 · Avocetas. Para cualquier lista, la frecuencia de inicios de una progresión finita que la conserve pierde a lo sumo el error elegido frente a la frecuencia de la lista. -/
namespace CodexBAvocetasCuantosIniciosConservanUnaListaConcreta
open Salidas (T iterar sumar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria)
open CodexBAvocetasDosExtremosDeUnaListaQueSeRepite (Anclas Fila exige)
open CodexBAvocetasUnaSolaCopiaPermiteDecidirLaRepeticion (Repite)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo anterior)
open CodexBAvocetasUnCortePosteriorQueSirveSiempre (plazo)
open CodexBAvocetasElCosteDeRetirarElPlazo (factor)
open CodexBAvocetasUnaDensidadPositivaCalculablePorFecha (inicial)
open CodexBAvocetasUnSoloConjuntoDeExcepcionesParaLosDosRelojes (malos cuantos buenos)
open CodexBAvocetasLaListaCompletaYElCuadroCalculable (lista exacta igual cuadro contiene completa traslada)
open CodexBAvocetasUnaTablaPeriodicaParaLasDosFechas (periodo limite tabla modulo positiva acierta precisa)
open CodexBAvocetasLaLeyDeLaListaCompletaDeEncuentros (ajuste aproxima ley uniforme error)
open Finset Filter Topology
open CodexBPeriodicas (cuenta)
open CodexBDatosPeriodicos (Tabla dif Ajuste Aproximable)
open CodexBMediaComun (media)
open CodexBLeyDeUnaTabla (freq dato)
open CodexBLeyUniformeDatos (Ley existe margen unidad absoluta)
open scoped Classical
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {P : Finset ℕ} {I J : Finset (ℕ × ℕ)}
variable {δ : (Finset (ℕ × ℕ) → Prop) → ℝ} {ε μ : ℝ}
variable {X Y Z₀ : Finset (ℕ × ℕ) → Prop} {F : Finset (Finset (ℕ × ℕ))}
open CodexBAvocetasLaProbabilidadDeUnaListaFueraDeUnCatalogo (catalogo fuera junta)
open CodexBAvocetasUnaListaConDensidadPositiva (masa alguna)
open CodexBAvocetasLasListasQueEmpiezanTarde (Tardia grande)
open CodexBAvocetasLosIniciosDescartadosPorUnaListaDeSaltos (fallos suma bien conserva)
open CodexBAvocetasUnaTablaPeriodicaParaTodosLosTiempos (minimo escala)
open CodexBAvocetasUnCorteExplicitoParaCualquierPrecision (corte)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasElDescensoYLaHoraDelPrimerSocio (eje)
open CodexBAvocetasUnMismoPasoParaCasiTodasLasListas (precision lugar presupuesto expresion)
open CodexBAvocetasLaListaSeRepiteDuranteTodosLosSaltos (Serie no_vacia cuenta_serie)

theorem margen_serie (l : limite (precision b C)≤N) (p : 0<N) (I : Finset (ℕ × ℕ)) :
    media (fun n=>lista n=I) N ≤
      media (Serie I (periodo (precision b C)) (2^b)) N+(1/2:ℝ)^C := by
  have q : (2:ℝ)^C*cuenta (fun n=>lista n=I) N ≤
      (2:ℝ)^C*cuenta (Serie I (periodo (precision b C)) (2^b)) N+N := by
    exact_mod_cast cuenta_serie l I
  have a : (0:ℝ)<N := by exact_mod_cast p
  rw [media,media,div_pow,one_pow,div_le_iff₀ a,add_mul,div_mul_cancel₀ _ a.ne',
    div_mul_eq_mul_div,one_mul,add_comm _ ((N:ℝ)/2^C),←sub_le_iff_le_add,le_div_iff₀ (by positivity),sub_mul]
  linarith only [q]

theorem frecuentes (l : Ley lista δ) (e : 0<masa δ I) :
    ∃C,∀b,∀ᶠ N in atTop,masa δ I/2 <
      media (Serie I (periodo (precision b C)) (2^b)) N := by
  obtain ⟨C,u⟩ := exists_pow_lt_of_lt_one (show 0<masa δ I/4 by positivity)
    (show (1/2:ℝ)<1 by norm_num)
  have t : Tendsto (media (fun n=>lista n=I)) atTop (𝓝 (masa δ I)) := l (fun J=>J=I)
  have a := t.eventually (Ioi_mem_nhds (show 3*(masa δ I)/4<masa δ I by linarith))
  refine ⟨C,fun b=>?_⟩
  filter_upwards [a,eventually_ge_atTop (limite (precision b C)),eventually_gt_atTop 0]
    with N h g p
  have z := margen_serie g p I
  change 3*masa δ I/4<media (fun n=>lista n=I) N at h
  linarith only [h,z,u]

end CodexBAvocetasCuantosIniciosConservanUnaListaConcreta
#print axioms CodexBAvocetasCuantosIniciosConservanUnaListaConcreta.margen_serie
#print axioms CodexBAvocetasCuantosIniciosConservanUnaListaConcreta.frecuentes
