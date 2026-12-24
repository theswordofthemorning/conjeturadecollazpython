import CodexBAvocetasLaListaCompletaYElCuadroCalculable

/- Codex B · R1579 · Avocetas. Una tabla periódica de listas finitas estima toda la frontera de encuentros del origen y permite fijar de antemano una cota simultánea del error. -/
namespace CodexBAvocetasUnaTablaPeriodicaParaLasDosFechas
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

def periodo (B : ℕ) := escala (B+1)
def limite (B : ℕ) := minimo (B+1)
def tabla (B n : ℕ) := cuadro (corte (B+2)) (periodo B+n%periodo B)

theorem modulo (B : ℕ) : Tabla (periodo B) (tabla B) := by
  intro n m h
  unfold tabla
  rw [show n%periodo B=m%periodo B from h]

theorem positiva (B : ℕ) : 0<periodo B := alto _

theorem misma (l : periodo B≤n) : tabla B n=cuadro (corte (B+2)) n := by
  have q := Nat.div_pos l (positiva B)
  have e : periodo B+n%periodo B+periodo B*(n/periodo B-1)=n := by
    have a := Nat.mod_add_div n (periodo B)
    have v := congrArg (fun k=>periodo B*k) (Nat.sub_add_cancel (show 1≤n/periodo B from q))
    rw [Nat.mul_succ] at v
    omega
  have u := traslada (H:=corte (B+2)) (Nat.le_add_right (periodo B) (n%periodo B))
    (n/periodo B-1)
  change cuadro (corte (B+2)) (periodo B+n%periodo B+periodo B*(n/periodo B-1))=tabla B n at u
  rw [e] at u
  exact u.symm

theorem acierta (l : n<N) (v : n∉malos B N) : tabla B n=lista n := by
  obtain ⟨a,t,_⟩ := buenos l v
  exact (misma a).trans (completa t).symm

theorem precisa (t : limite B≤N) : 2^B*cuenta (dif lista (tabla B)) N≤N := by
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (cuantos t)
  intro n w
  obtain ⟨u,v⟩ := mem_filter.mp w
  exact Classical.byContradiction fun z=>v (acierta (mem_range.mp u) z).symm

end CodexBAvocetasUnaTablaPeriodicaParaLasDosFechas
#print axioms CodexBAvocetasUnaTablaPeriodicaParaLasDosFechas.modulo
#print axioms CodexBAvocetasUnaTablaPeriodicaParaLasDosFechas.positiva
#print axioms CodexBAvocetasUnaTablaPeriodicaParaLasDosFechas.misma
#print axioms CodexBAvocetasUnaTablaPeriodicaParaLasDosFechas.acierta
#print axioms CodexBAvocetasUnaTablaPeriodicaParaLasDosFechas.precisa
