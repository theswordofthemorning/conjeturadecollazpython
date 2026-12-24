import CodexBAvocetasUnMismoPasoParaCasiTodasLasListas

/- Codex B · R1587 · Avocetas. A la precisión calculada, todos los inicios fuera del conjunto acotado comparten su lista completa con los dos elevado a b traslados siguientes. Todos esos orígenes descienden. -/
namespace CodexBAvocetasLaListaSeRepiteDuranteTodosLosSaltos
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

def Serie (I : Finset (ℕ × ℕ)) (m L n : ℕ) :=
  ∀j≤L,Lista (n+m*j) I ∧ ∃D,iterar D (n+m*j)<n+m*j

theorem familia (l : limite (precision b C)≤N) :
    ∃F : Finset ℕ,2^C*F.card≤N ∧ ∀n<N,n∉F →
      Serie (lista n) (periodo (precision b C)) (2^b) n := by
  refine ⟨_,presupuesto l,fun n h t j r=>?_⟩
  exact ⟨igual.mp (conserva h (lugar l) t r),(bien h (lugar l) t r).2⟩

theorem no_vacia (t : Serie I m L n) : ∃D,(D,0)∈I := by
  obtain ⟨v,D,a⟩ := t 0 (Nat.zero_le _)
  obtain ⟨i,_,k,g,h⟩ := inferior (eje.mpr a)
  rw [show k=0 by omega] at h
  exact ⟨i,(v i 0).mpr h⟩

theorem cuenta_serie (l : limite (precision b C)≤N) (I : Finset (ℕ × ℕ)) :
    2^C*cuenta (fun n=>lista n=I) N ≤
      2^C*cuenta (Serie I (periodo (precision b C)) (2^b)) N + N := by
  obtain ⟨F,p,h⟩ := familia l
  have a : (range N).filter (fun n=>lista n=I) ⊆
      (range N).filter (Serie I (periodo (precision b C)) (2^b)) ∪ F := by
    intro n t
    obtain ⟨u,e⟩ := mem_filter.mp t
    by_cases g : n∈F
    · exact mem_union_right _ g
    exact mem_union_left _ (mem_filter.mpr ⟨u,e ▸ h n (mem_range.mp u) g⟩)
  have q := Nat.mul_le_mul_left (2^C) ((card_le_card a).trans (card_union_le ..))
  rw [mul_add] at q
  have c (P : ℕ → Prop) [DecidablePred P] : cuenta P N=((range N).filter P).card := by
    unfold cuenta
    apply congrArg Finset.card
    ext n
    simp only [mem_filter]
  rw [c (fun n=>lista n=I),c (Serie I (periodo (precision b C)) (2^b))]
  exact q.trans (Nat.add_le_add_left p _)

end CodexBAvocetasLaListaSeRepiteDuranteTodosLosSaltos
#print axioms CodexBAvocetasLaListaSeRepiteDuranteTodosLosSaltos.familia
#print axioms CodexBAvocetasLaListaSeRepiteDuranteTodosLosSaltos.no_vacia
#print axioms CodexBAvocetasLaListaSeRepiteDuranteTodosLosSaltos.cuenta_serie
