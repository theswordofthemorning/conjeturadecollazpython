import CodexBAvocetasUnaDensidadPositivaCalculablePorFecha

/- Codex B · R1532 · Avocetas. Para toda pregunta que exige seguir ganando hasta el corte de la tabla, la densidad cae por debajo del margen de esa tabla, y ganar para siempre tiene densidad cero. -/
namespace CodexBAvocetasCuantoPesaLaEsperaIndefinida
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta (Estima)
open CodexBAvocetasUnCorteExplicitoParaCualquierPrecision (corte completo)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasElPeriodoDeLaPruebaConCorte (todos)
open Finset
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
variable {P R U₀ X₀ Z₀ : Finset ℕ}
open CodexBAvocetasUnaTablaPeriodicaParaTodosLosTiempos (escala minimo tabla perfil alto precisa)
open Filter Topology
open CodexBPeriodicas (cuenta)
open CodexBDatosPeriodicos (Tabla dif Ajuste Aproximable)
open CodexBMediaComun (media)
open CodexBDatosEnFilas (recta conjunto)
open CodexBLeyDeUnaTabla (freq dato)
open CodexBLeyUniformeDatos (Ley existe margen unidad absoluta)
open scoped Classical
variable {δ : ((ℕ → Prop) → Prop) → ℝ} {ε μ : ℝ}
open CodexBAvocetasLaAproximacionDeLaListaInfinita (modulo cantidad ajuste aproxima)
open CodexBAvocetasLaLeyDeCualquierPreguntaSobreElPerfil (fecha margen_explicito perfil_entero)
open CodexBAvocetasDosListasParaElMismoDestino (libres sin)
open CodexBAvocetasUnCortePosteriorQueSirveSiempre (plazo)
open CodexBAvocetasElCosteDeRetirarElPlazo (factor densidad)

theorem tarda (l : Ley perfil δ) (B : ℕ) (A : (ℕ → Prop) → Prop)
    (h : ∀t,A t → ∃d≥corte (B+2),t d) : δ A≤(1/2:ℝ)^B := by
  have z : dato (tabla (B+1)) A=fun _=>False := by
    funext n
    apply propext
    simp only [iff_false]
    intro t
    obtain ⟨d,q,u⟩ := h (tabla (B+1) n) t
    exact q.not_gt u.1
  have v := margen_explicito l B A
  rw [freq,z,media,cuenta] at v
  simp only [filter_false,card_empty,Nat.cast_zero,zero_div,sub_zero] at v
  exact (le_abs_self _).trans v

theorem nunca (l : Ley perfil δ) : δ (fun t=>∀d,t d)=0 := by
  refine le_antisymm ?_ (unidad l _).1
  by_contra! v
  obtain ⟨B,u⟩ := exists_pow_lt_of_lt_one v (show (1/2:ℝ)<1 by norm_num)
  exact u.not_ge (tarda l B (fun t=>∀d,t d) (fun _ h=>⟨_,le_rfl,h _⟩))

theorem cero : Tendsto (media (fun n=>∀d,Solo d n)) atTop (𝓝 0) := by
  obtain ⟨δ,l⟩ := perfil_entero
  rw [←nunca l]
  exact l (fun t=>∀d,t d)

end CodexBAvocetasCuantoPesaLaEsperaIndefinida
#print axioms CodexBAvocetasCuantoPesaLaEsperaIndefinida.tarda
#print axioms CodexBAvocetasCuantoPesaLaEsperaIndefinida.nunca
#print axioms CodexBAvocetasCuantoPesaLaEsperaIndefinida.cero
