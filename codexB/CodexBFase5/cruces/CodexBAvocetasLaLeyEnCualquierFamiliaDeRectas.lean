import CodexBAvocetasLaLeyDeCualquierPreguntaSobreElPerfil

/- Codex B · R1530 · Avocetas. También existe una única ley para los perfiles completos observados juntos en cualquier lista finita de progresiones, con las preguntas elegidas después de fijar el margen. -/
namespace CodexBAvocetasLaLeyEnCualquierFamiliaDeRectas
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

theorem familia (r u : ℕ) : ∃δ,Ley (fun n=>perfil (r+u*n)) δ :=
  existe (recta aproxima r u)

theorem simultanea {ι : Type} [Finite ι] (r u : ι → ℕ) :
    ∃δ,Ley (fun n i=>perfil (r i+u i*n)) δ ∧ ∀ε>0,
      ∀ᶠ N in atTop,∀A,|freq (fun n i=>perfil (r i+u i*n)) A N-δ A|<ε := by
  have h := conjunto aproxima r u
  obtain ⟨v,l⟩ := existe h
  exact ⟨v,l,fun _ e=>absoluta h l e⟩

theorem misma_fecha {ι : Type} [Finite ι] (r u : ι → ℕ) (d : ι → ℕ) :
    ∃μ : ℝ,Tendsto (media (fun n=>∀i,Solo (d i) (r i+u i*n))) atTop (𝓝 μ) := by
  obtain ⟨v,l,_⟩ := simultanea r u
  exact ⟨_,l (fun f=>∀i,f i (d i))⟩

end CodexBAvocetasLaLeyEnCualquierFamiliaDeRectas
#print axioms CodexBAvocetasLaLeyEnCualquierFamiliaDeRectas.familia
#print axioms CodexBAvocetasLaLeyEnCualquierFamiliaDeRectas.simultanea
#print axioms CodexBAvocetasLaLeyEnCualquierFamiliaDeRectas.misma_fecha
