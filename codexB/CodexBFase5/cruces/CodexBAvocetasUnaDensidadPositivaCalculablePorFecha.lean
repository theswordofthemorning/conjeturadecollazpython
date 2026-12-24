import CodexBAvocetasLaLeyEnCualquierFamiliaDeRectas

/- Codex B · R1531 · Avocetas. La densidad natural de ganadores sin plazo es positiva con cota inferior explícita y se aproxima por una fracción finita con cualquier precisión binaria. -/
namespace CodexBAvocetasUnaDensidadPositivaCalculablePorFecha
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

theorem inicial (a : 0<d) (l : 2^(plazo d)≤N) :
    1≤(factor d:ℝ)*media (Solo d) N := by
  have q : 0<N := lt_of_lt_of_le (by positivity) l
  have t : (libres d N).card≤cuenta (Solo d) N := by
    apply card_le_card
    intro n b
    obtain ⟨u,h⟩ := sin.mp b
    exact mem_filter.mpr ⟨mem_range.mpr u.2,h⟩
  have w := (densidad a l).le.trans (Nat.mul_le_mul_left _ t)
  rw [media,←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast w

theorem positiva (l : Ley perfil δ) (a : 0<d) :
    1≤(factor d:ℝ)*δ (fun t=>t d) ∧ 0<δ (fun t=>t d) := by
  have t : 1≤(factor d:ℝ)*δ (fun t=>t d) := by
    apply ge_of_tendsto ((fecha l d).const_mul (factor d:ℝ))
    exact (eventually_ge_atTop _).mono fun _ h=>inicial a h
  refine ⟨t,?_⟩
  by_contra! h
  have q := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (factor d)) h
  linarith only [q,t]

theorem aproximable (a : 0<d) :
    ∃μ : ℝ,0<μ ∧ Tendsto (media (Solo d)) atTop (𝓝 μ) ∧
      ∀B,|μ-media (fun n=>tabla (B+1) n d) (escala (B+1))|≤(1/2:ℝ)^B := by
  obtain ⟨δ,l⟩ := perfil_entero
  exact ⟨_,(positiva l a).2,fecha l d,fun B=>margen_explicito l B (fun t=>t d)⟩

end CodexBAvocetasUnaDensidadPositivaCalculablePorFecha
#print axioms CodexBAvocetasUnaDensidadPositivaCalculablePorFecha.inicial
#print axioms CodexBAvocetasUnaDensidadPositivaCalculablePorFecha.positiva
#print axioms CodexBAvocetasUnaDensidadPositivaCalculablePorFecha.aproximable
