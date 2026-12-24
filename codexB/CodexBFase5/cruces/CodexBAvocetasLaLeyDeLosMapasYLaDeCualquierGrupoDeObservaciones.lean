import CodexBAvocetasElMenorPlazoParaVerUnaPropiedadDeLaTabla

/- Codex B · R1792 · Avocetas. Coberturas simultáneas de presupuestos distintos se comprueban sobre un mismo conjunto de cortes. -/
namespace CodexBAvocetasLaLeyDeLosMapasYLaDeCualquierGrupoDeObservaciones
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
open CodexBAvocetasUnaListaExactaDeBloquesQueContieneTambienLasAusencias (tramo bloques catalogo valor retorno mesa)
open CodexBAvocetasElMenorPlazoParaVerUnaPropiedadDeLaTabla (cantidad Visita comprueba limite falla)

variable {f : ℚ → X} {g : ℕ → X}

def anota (d : ℕ) (ω : ℚ) (i : ℕ) := Finales i d ω

theorem con_vueltas (t : Ajustable B ω) (p : 0<d) (q : 0≤ω) :
    Norma B (borde (B+d) ω) (Plano B d ω) (anota d ω) := by
  constructor
  · intro θ η u v h
    funext y
    exact propext (plano u.1 u.2 v.1 q h y)
  intro i
  funext y
  exact propext (ley t p i y)

theorem conjunto {u : ℚ → Y} {v : ℕ → Y} (a : Norma B F f g) (b : Norma B G u v) :
    Norma B (F ∪ G) (fun θ=>(f θ,u θ)) (fun i=>(g i,v i)) := by
  constructor
  · intro θ η p q h
    exact Prod.ext (a.1 _ _ p q (fun t e=>h t (mem_union_left _ e)))
      (b.1 _ _ p q (fun t e=>h t (mem_union_right _ e)))
  intro r
  exact Prod.ext (a.2 r) (b.2 r)

end CodexBAvocetasLaLeyDeLosMapasYLaDeCualquierGrupoDeObservaciones
#print axioms CodexBAvocetasLaLeyDeLosMapasYLaDeCualquierGrupoDeObservaciones.con_vueltas
#print axioms CodexBAvocetasLaLeyDeLosMapasYLaDeCualquierGrupoDeObservaciones.conjunto
