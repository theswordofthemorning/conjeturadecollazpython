import CodexBAvocetasLaAproximacionDeLaListaInfinita

/- Codex B · R1529 · Avocetas. Todas las preguntas sobre la lista infinita de respuestas poseen densidad natural y la misma tabla da una cota de error independiente de la pregunta. -/
namespace CodexBAvocetasLaLeyDeCualquierPreguntaSobreElPerfil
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

theorem perfil_entero : ∃δ,Ley perfil δ := existe aproxima

theorem uniforme (h : Ley perfil δ) (e : 0<ε) :
    ∀ᶠ N in atTop,∀A,|freq perfil A N-δ A|<ε :=
  absoluta aproxima h e

theorem margen_explicito (h : Ley perfil δ) (B : ℕ) (A : (ℕ → Prop) → Prop) :
    |δ A-freq (tabla (B+1)) A (escala (B+1))|≤(1/2:ℝ)^B := by
  have u := margen (alto (B+1)) (modulo (B+1)) (by positivity) (ajuste (B+1)) h A
  rw [pow_succ] at u
  linarith only [u]

theorem fecha (h : Ley perfil δ) (d : ℕ) :
    Tendsto (media (Solo d)) atTop (𝓝 (δ (fun t=>t d))) :=
  h (fun t=>t d)

end CodexBAvocetasLaLeyDeCualquierPreguntaSobreElPerfil
#print axioms CodexBAvocetasLaLeyDeCualquierPreguntaSobreElPerfil.perfil_entero
#print axioms CodexBAvocetasLaLeyDeCualquierPreguntaSobreElPerfil.uniforme
#print axioms CodexBAvocetasLaLeyDeCualquierPreguntaSobreElPerfil.margen_explicito
#print axioms CodexBAvocetasLaLeyDeCualquierPreguntaSobreElPerfil.fecha
