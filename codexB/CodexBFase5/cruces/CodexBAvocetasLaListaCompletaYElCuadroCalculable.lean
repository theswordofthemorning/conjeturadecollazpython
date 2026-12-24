import CodexBAvocetasUnSoloConjuntoDeExcepcionesParaLosDosRelojes

/- Codex B · R1578 · Avocetas. La lista mínima de cada origen coincide con el filtro computable del cuadro si todas las esquinas caben en él. -/
namespace CodexBAvocetasLaListaCompletaYElCuadroCalculable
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
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria cuenta)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {P : Finset ℕ} {I J : Finset (ℕ × ℕ)}
open CodexBAvocetasElPesoNecesarioParaSeguirArriba (pesados fuera)
open CodexBAvocetasLosPesosGrandesEnUnIntervaloCualquiera (escasos)
open CodexBAvocetasUnSoloConjuntoDeExcepcionesParaLosDosRelojes (malos cuantos buenos)
open CodexBAvocetasDiagramasFinitosQueSeRepitenSinCota (unica)

noncomputable def lista (n : ℕ) := Classical.choose (hay_lista n)

theorem exacta (n : ℕ) : Lista n (lista n) := Classical.choose_spec (hay_lista n)

theorem igual : lista n=I ↔ Lista n I :=
  ⟨fun h=>h ▸ exacta n,unica (exacta n)⟩

local instance (n d k : ℕ) : Decidable (Cita n d k) := by
  unfold Cita
  infer_instance

local instance (n d k : ℕ) : Decidable (Esquina n d k) := by
  unfold Esquina
  infer_instance

def cuadro (H n : ℕ) :=
  ((range (H+1)) ×ˢ (range (H+1))).filter (fun t=>Esquina n t.1 t.2)

theorem contiene : (d,k)∈cuadro H n ↔ (d≤H ∧ k≤H) ∧ Esquina n d k := by
  simp only [cuadro,mem_filter,mem_product,mem_range,Nat.lt_succ_iff]

theorem completa (h : Termina n H) : lista n=cuadro H n := by
  apply igual.mpr
  intro d k
  rw [contiene]
  exact ⟨And.right,fun t=>⟨h _ _ t,t⟩⟩

theorem traslada (l : paso H≤n) (q : ℕ) :
    cuadro H (n+paso H*q)=cuadro H n := by
  ext ⟨d,k⟩
  rw [contiene,contiene]
  exact and_congr_right (fun h=>cara l h.1 h.2 q)

end CodexBAvocetasLaListaCompletaYElCuadroCalculable
#print axioms CodexBAvocetasLaListaCompletaYElCuadroCalculable.exacta
#print axioms CodexBAvocetasLaListaCompletaYElCuadroCalculable.igual
#print axioms CodexBAvocetasLaListaCompletaYElCuadroCalculable.contiene
#print axioms CodexBAvocetasLaListaCompletaYElCuadroCalculable.completa
#print axioms CodexBAvocetasLaListaCompletaYElCuadroCalculable.traslada
