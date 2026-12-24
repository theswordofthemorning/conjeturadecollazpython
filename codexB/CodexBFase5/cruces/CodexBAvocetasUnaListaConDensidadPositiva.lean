import CodexBAvocetasLaProbabilidadDeUnaListaFueraDeUnCatalogo

/- Codex B · R1583 · Avocetas. Toda condición de densidad positiva sobre el diagrama contiene una lista determinada que se da con densidad positiva. -/
namespace CodexBAvocetasUnaListaConDensidadPositiva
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

noncomputable def masa (δ : (Finset (ℕ × ℕ) → Prop) → ℝ) (I : Finset (ℕ × ℕ)) :=
  δ (fun J=>J=I)

theorem nulas (l : Ley lista δ) (u : ∀I,X I → masa δ I≤0) (F : Finset (Finset (ℕ × ℕ))) :
    δ (fun I=>I∈F ∧ X I)≤0 := by
  induction F using Finset.induction_on with
  | empty =>
    apply le_of_tendsto (l _)
    refine Eventually.of_forall (fun N=>?_)
    simp [freq,media,cuenta,show dato lista (fun _=>False)=fun _=>False from rfl]
  | @insert a F _ ih =>
    by_cases t : X a
    · have h := junta (X:=fun I=>I∈insert a F ∧ X I)
        (Y:=fun I=>I=a) (Z₀:=fun I=>I∈F ∧ X I) l
        (fun _ v=>(mem_insert.mp v.1).imp_right fun r=>⟨r,v.2⟩)
      exact h.trans (add_nonpos (u a t) ih)
    have e : (fun I=>I∈insert a F ∧ X I)=(fun I=>I∈F ∧ X I) := by
      funext I
      apply propext
      rw [mem_insert]
      constructor
      · rintro ⟨rfl|h,v⟩
        · exact False.elim (t v)
        exact ⟨h,v⟩
      exact fun h=>⟨.inr h.1,h.2⟩
    rw [e]
    exact ih

theorem alguna (l : Ley lista δ) (p : 0<δ X) : ∃I,X I ∧ 0<masa δ I := by
  by_contra! h
  obtain ⟨B,t⟩ := exists_pow_lt_of_lt_one p (show (1/2:ℝ)<1 by norm_num)
  have a := nulas l h (catalogo B)
  have v := fuera l B
  have g := junta (X:=X) (Y:=fun I=>I∈catalogo B ∧ X I) (Z₀:=fun I=>I∉catalogo B) l
    (fun I q=>(em (I∈catalogo B)).imp_left fun b=>⟨b,q⟩)
  linarith only [g,a,v,t]

end CodexBAvocetasUnaListaConDensidadPositiva
#print axioms CodexBAvocetasUnaListaConDensidadPositiva.nulas
#print axioms CodexBAvocetasUnaListaConDensidadPositiva.alguna
