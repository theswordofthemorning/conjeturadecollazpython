import CodexBAvocetasCualquierListaDeFechasPideSoloUnNumeroLinealDeCortes

/- Codex B · R1790 · Avocetas. Cualquier bloque de mapas vuelve en tramos de longitud acotada y se obtiene una lista exacta. -/
namespace CodexBAvocetasUnaListaExactaDeBloquesQueContieneTambienLasAusencias
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase rango)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (diferente)
open CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto (Admisible)
open CodexBAvocetasUnCorteRacionalPorCadaPesoQueSeVaALeer (umbral guia plantilla)
open CodexBAvocetasLaParticionDeUnIntervaloPorUnConjuntoFinito (Grupo extremos derecha izquierda entorno)
open CodexBAvocetasLosMismosCortesParaTodosLosFinales (borde)
open CodexBAvocetasTodaLaTablaDeRespuestasEsConstanteEntreCortes (Plano plano)
open CodexBAvocetasLasTablasDeTodosLosLargosSeLeenEnUnaListaFinita (Lista Finales)
open CodexBAvocetasLaDistanciaParaEncontrarUnEmpateSoloDependeDelPresupuesto (Ajustable ajustable fijo)
open CodexBAvocetasUnaMemoriaDeAjusteQueNoCreceConElFinal (ley)
open Finset
variable {α β γ δ θ η ω : ℚ}
variable {i j k n p q h a b d B H L M N K R : ℕ}
variable {F G : Finset ℚ}
variable {X Y : Type}
open CodexBAvocetasMoverTodosLosCortesAUnaFechaAnterior (Valida gira preimagen atras valida avanza mismo)
open CodexBAvocetasCualquierListaDeFechasPideSoloUnNumeroLinealDeCortes (Escalon Norma secuencia ventanal tabla cortes_ventana)

variable {f : ℚ → X} {g : ℕ → X}

def tramo (g : ℕ → X) (H r : ℕ) (j : Fin H) := g (r+j.val)

theorem bloques (e : Norma B F f g) (H : ℕ) :
    Norma B (ventanal F H) (secuencia f H) (tramo g H) := by
  refine ⟨tabla e.1 H,fun r=>?_⟩
  funext j
  rw [tramo,secuencia,avanza,show r+B+j.val=r+j.val+B by omega,e.2]

noncomputable def catalogo (F : Finset ℚ) (f : ℚ → X) : Finset X := by
  classical
  exact (extremos F).image f

theorem valor (e : Norma B F f g) (r : ℕ) : g (r+B)∈catalogo F f := by
  classical
  obtain ⟨θ,t,_,h⟩ := derecha F (rango r).1 (rango r).2
  have p := (mem_filter.mp t).2
  exact mem_image.mpr ⟨θ,t,((e.2 r).trans (e.1 _ _ (rango r) p h)).symm⟩

theorem retorno (e : Norma B F f g) {x : X} (h : x∈catalogo F f) :
    ∃H,∀n,∃i,n≤ i ∧ i<n+H ∧ g (i+B)=x := by
  classical
  obtain ⟨θ,t,rfl⟩ := mem_image.mp h
  have p := (mem_filter.mp t).2
  obtain ⟨H,v⟩ := entorno F p.1 p.2
  refine ⟨H,fun n=>?_⟩
  obtain ⟨i,l,u,y⟩ := v n
  exact ⟨i,l,u,(e.2 i).trans (e.1 _ _ p (rango i) y).symm⟩

theorem mesa (e : Norma B F f g) (H : ℕ) (x : Fin H → X) :
    (∃r,tramo g H (r+B)=x) ↔ x∈catalogo (ventanal F H) (secuencia f H) := by
  refine ⟨fun ⟨r,t⟩=>t ▸ valor (bloques e H) r,?_⟩
  intro t
  obtain ⟨K,u⟩ := retorno (bloques e H) t
  obtain ⟨r,_,_,w⟩ := u 0
  exact ⟨r,w⟩

end CodexBAvocetasUnaListaExactaDeBloquesQueContieneTambienLasAusencias
#print axioms CodexBAvocetasUnaListaExactaDeBloquesQueContieneTambienLasAusencias.bloques
#print axioms CodexBAvocetasUnaListaExactaDeBloquesQueContieneTambienLasAusencias.valor
#print axioms CodexBAvocetasUnaListaExactaDeBloquesQueContieneTambienLasAusencias.retorno
#print axioms CodexBAvocetasUnaListaExactaDeBloquesQueContieneTambienLasAusencias.mesa
