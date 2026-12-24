import CodexBAvocetasCuantosIniciosConservanUnaListaConcreta

/- Codex B · R1589 · Avocetas. Para cada demora positiva alguna lista de densidad positiva comienza aún más tarde, se repite a todo largo finito y nunca llena una progresión infinita. -/
namespace CodexBAvocetasTodosLosLargosFinitosPeroNingunaProgresionCompleta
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
open CodexBAvocetasCuantosIniciosConservanUnaListaConcreta (frecuentes)

theorem arbitrarios (e : 0<ε) (v : ∀ᶠ N in atTop, ε<media (Serie I m L) N) (M : ℕ) :
    ∃n>M,Serie I m L n := by
  obtain ⟨K,t⟩ := exists_nat_gt ((M+1:ℕ)/ε)
  obtain ⟨N,h,l,p⟩ := (v.and ((eventually_ge_atTop K).and (eventually_gt_atTop 0))).exists
  have a : (0:ℝ)<N := by exact_mod_cast p
  by_contra! q
  have g : cuenta (Serie I m L) N≤M+1 := by
    have u : (range N).filter (Serie I m L)⊆range (M+1) := by
      intro n b
      exact mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt fun f=>q _ f (mem_filter.mp b).2))
    exact (card_le_card u).trans_eq (card_range _)
  have z : ((M+1:ℕ):ℝ)/ε<N := t.trans_le (by exact_mod_cast l)
  rw [div_lt_iff₀ e] at z
  rw [media,lt_div_iff₀ a] at h
  have j : (cuenta (Serie I m L) N:ℝ)≤((M+1:ℕ):ℝ) := by exact_mod_cast g
  linarith only [z,h,j]

theorem todos (l : Ley lista δ) (p : 0<d) :
    ∃I,Tardia d I ∧ 0<masa δ I ∧ ¬Repite I ∧ (∃D,(D,0)∈I) ∧
      ∃C,∀b M,∃n>M,Serie I (6^(64*(2*(b+C)+27))) (2^b) n := by
  obtain ⟨I,a,e,u⟩ := grande l p
  obtain ⟨C,t⟩ := frecuentes l e
  have z : 0<masa δ I/2 := by positivity
  obtain ⟨n,_,g⟩ := arbitrarios z (t 0) 1
  refine ⟨I,a,e,u,no_vacia g,C,fun b M=>?_⟩
  rw [←expresion]
  exact arbitrarios z (t b) M

end CodexBAvocetasTodosLosLargosFinitosPeroNingunaProgresionCompleta
#print axioms CodexBAvocetasTodosLosLargosFinitosPeroNingunaProgresionCompleta.arbitrarios
#print axioms CodexBAvocetasTodosLosLargosFinitosPeroNingunaProgresionCompleta.todos
