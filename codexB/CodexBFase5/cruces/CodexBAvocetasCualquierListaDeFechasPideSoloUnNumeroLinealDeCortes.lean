import CodexBAvocetasMoverTodosLosCortesAUnaFechaAnterior

/- Codex B · R1789 · Avocetas. Un número lineal de cortes basta para ver patrones de mapas de todas las longitudes. -/
namespace CodexBAvocetasCualquierListaDeFechasPideSoloUnNumeroLinealDeCortes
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

def Escalon (F : Finset ℚ) (f : ℚ → X) :=
  ∀θ η,Valida θ → Valida η → Grupo F θ η → f θ=f η

def Norma (B : ℕ) (F : Finset ℚ) (f : ℚ → X) (g : ℕ → X) :=
  Escalon F f ∧ ∀r,g (r+B)=f (fase r)

def secuencia (f : ℚ → X) (H : ℕ) (θ : ℚ) (j : Fin H) := f (gira j.val θ)
def ventanal (F : Finset ℚ) (H : ℕ) := (range H).biUnion (atras F)

theorem tabla {f : ℚ → X} (h : Escalon F f) (H : ℕ) :
    Escalon (ventanal F H) (secuencia f H) := by
  intro θ η p q e
  funext j
  have t : Grupo (atras F j.val) θ η :=
    fun v l=>e v (mem_biUnion.mpr ⟨j.val,mem_range.mpr j.isLt,l⟩)
  exact h _ _ (valida p _) (valida q _) (mismo p q t)

theorem cortes_ventana (F : Finset ℚ) (H : ℕ) :
    (ventanal F H).card≤H*(F.card+1) := by
  apply le_trans (card_biUnion_le ..)
  calc
    _ ≤ ∑_j ∈ range H,(F.card+1) := by
      apply sum_le_sum
      intro j _
      exact (card_insert_le ..).trans (Nat.add_le_add_right card_image_le _)
    _ = _ := by simp

end CodexBAvocetasCualquierListaDeFechasPideSoloUnNumeroLinealDeCortes
#print axioms CodexBAvocetasCualquierListaDeFechasPideSoloUnNumeroLinealDeCortes.tabla
#print axioms CodexBAvocetasCualquierListaDeFechasPideSoloUnNumeroLinealDeCortes.cortes_ventana
