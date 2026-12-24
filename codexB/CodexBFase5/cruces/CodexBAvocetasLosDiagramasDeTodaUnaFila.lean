import CodexBAvocetasLaLeyDeLaListaCompletaDeEncuentros

/- Codex B · R1581 · Avocetas. La ley conjunta de todas las listas de una familia lineal finita existe para el mismo índice y cubre cualquier pregunta sobre las listas. -/
namespace CodexBAvocetasLosDiagramasDeTodaUnaFila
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
open CodexBAvocetasLaLeyDeLaListaCompletaDeEncuentros (ajuste aproxima ley uniforme error)

theorem familia (r u : ℕ) : ∃δ,Ley (fun n=>lista (r+u*n)) δ :=
  existe (recta aproxima r u)

theorem simultanea {ι : Type} [Finite ι] (r u : ι → ℕ) :
    ∃δ,Ley (fun n i=>lista (r i+u i*n)) δ ∧ ∀ε>0,
      ∀ᶠ N in atTop,∀A,|freq (fun n i=>lista (r i+u i*n)) A N-δ A|<ε := by
  have h := conjunto aproxima r u
  obtain ⟨v,l⟩ := existe h
  exact ⟨v,l,fun _ e=>absoluta h l e⟩

theorem cualquier_conjunto {ι : Type} [Finite ι] (r u : ι → ℕ)
    (S : (ι → Finset (ℕ × ℕ)) → Prop) :
    ∃μ : ℝ,Tendsto (media (fun n=>S (fun i=>lista (r i+u i*n)))) atTop (𝓝 μ) := by
  obtain ⟨v,l,_⟩ := simultanea r u
  exact ⟨_,l S⟩

end CodexBAvocetasLosDiagramasDeTodaUnaFila
#print axioms CodexBAvocetasLosDiagramasDeTodaUnaFila.familia
#print axioms CodexBAvocetasLosDiagramasDeTodaUnaFila.simultanea
#print axioms CodexBAvocetasLosDiagramasDeTodaUnaFila.cualquier_conjunto
