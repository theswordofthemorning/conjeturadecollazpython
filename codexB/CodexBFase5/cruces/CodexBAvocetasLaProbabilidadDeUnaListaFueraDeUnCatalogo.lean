import CodexBAvocetasLosDiagramasDeTodaUnaFila

/- Codex B · R1582 · Avocetas. La masa que queda fuera del catálogo de una tabla se acota con cualquier precisión. Se puede sumar la cota de dos condiciones. -/
namespace CodexBAvocetasLaProbabilidadDeUnaListaFueraDeUnCatalogo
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

def catalogo (B : ℕ) := (range (periodo (B+1))).image (tabla (B+1))

theorem fuera (l : Ley lista δ) (B : ℕ) :
    δ (fun I=>I∉catalogo B)≤(1/2:ℝ)^B := by
  have z : dato (tabla (B+1)) (fun I=>I∉catalogo B)=fun _=>False := by
    funext n
    apply propext
    simp only [iff_false]
    intro t
    have v : n%periodo (B+1)≡n [MOD periodo (B+1)] := by
      show n%periodo (B+1)%periodo (B+1)=n%periodo (B+1)
      rw [Nat.mod_mod]
    exact t (mem_image.mpr ⟨_,mem_range.mpr (Nat.mod_lt n (positiva _)),modulo _ v⟩)
  have u := error l B (fun I=>I∉catalogo B)
  rw [freq,z,media,cuenta] at u
  simp only [filter_false,card_empty,Nat.cast_zero,zero_div,sub_zero] at u
  exact (le_abs_self _).trans u

theorem junta (l : Ley lista δ) (h : ∀I,X I → Y I ∨ Z₀ I) :
    δ X≤δ Y+δ Z₀ := by
  apply le_of_tendsto_of_tendsto (l X) ((l Y).add (l Z₀))
  refine Eventually.of_forall (fun N=>?_)
  have v : (range N).filter (dato lista X) ⊆
      (range N).filter (dato lista Y) ∪ (range N).filter (dato lista Z₀) := by
    intro n t
    obtain ⟨a,u⟩ := mem_filter.mp t
    exact mem_union.mpr ((h _ u).imp (fun b=>mem_filter.mpr ⟨a,b⟩) (fun b=>mem_filter.mpr ⟨a,b⟩))
  have q := (card_le_card v).trans (card_union_le ..)
  simp only [freq,media,cuenta,←add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast q) (Nat.cast_nonneg _)

end CodexBAvocetasLaProbabilidadDeUnaListaFueraDeUnCatalogo
#print axioms CodexBAvocetasLaProbabilidadDeUnaListaFueraDeUnCatalogo.fuera
#print axioms CodexBAvocetasLaProbabilidadDeUnaListaFueraDeUnCatalogo.junta
