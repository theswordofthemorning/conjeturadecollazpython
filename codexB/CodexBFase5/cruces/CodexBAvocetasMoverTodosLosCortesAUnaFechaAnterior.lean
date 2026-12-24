import CodexBAvocetasUnaMemoriaDeAjusteQueNoCreceConElFinal

/- Codex B · R1788 · Avocetas. Para adelantar j posiciones la pregunta basta una división por corte y un corte en la vuelta. -/
namespace CodexBAvocetasMoverTodosLosCortesAUnaFechaAnterior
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

open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo)

def Valida (θ : ℚ) := 1/3<θ ∧ θ≤1
def gira (j : ℕ) (θ : ℚ) :=
  if θ≤umbral j then θ*(3*fase j) else θ*fase j
def preimagen (j : ℕ) (u : ℚ) := if fase j≤u then u/(3*fase j) else u/fase j
def atras (F : Finset ℚ) (j : ℕ) := insert (umbral j) (F.image (preimagen j))

theorem valida (p : Valida θ) (j : ℕ) : Valida (gira j θ) := by
  have a := (rango j).1
  have b := (rango j).2
  have z : 0<fase j := by linarith
  have v := mul_lt_mul_of_pos_right p.1 z
  have w := mul_le_of_le_one_left z.le p.2
  rw [gira,umbral]
  split
  next h => exact ⟨by linarith,(le_div_iff₀ (by positivity)).mp h⟩
  next h =>
    rw [not_le,div_lt_iff₀ (by positivity)] at h
    exact ⟨by linarith,w.trans b⟩

theorem avanza (i j : ℕ) : gira j (fase i)=fase (i+j) := by
  have t := CodexBAvocetasUnCorteRacionalPorCadaPesoQueSeVaALeer.linea i j
  have u := CodexBAvocetasUnCorteRacionalPorCadaPesoQueSeVaALeer.doble i j
  have m := CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun.monotono (by omega : i≤ i+j)
  rw [CodexBAvocetasUnaSolaNormalizacionEnCadaFecha.cambia,gira]
  split
  next p =>
    have z := t.mp p
    have e : minimo j=
        minimo (i+j)-minimo i+1 := by omega
    rw [show fase j=factor j (minimo j) from rfl,e,factor,factor,pow_succ]
    field_simp
  next p =>
    have z := mt t.mpr p
    rw [show minimo (i+j)-minimo i=
        minimo j by omega]
    rfl

theorem mismo (p : Valida θ) (q : Valida η) (h : Grupo (atras F j) θ η) :
    Grupo F (gira j θ) (gira j η) := by
  intro u l
  have a := h _ (mem_insert_self ..)
  have b := h _ (mem_insert_of_mem (mem_image_of_mem (preimagen j) l))
  have z : 0<fase j := by linarith only [(rango j).1]
  by_cases x : θ≤umbral j
  · rw [gira,gira,ite_eq_left x,ite_eq_left (a.mp x)]
    by_cases y : fase j≤u
    · rw [preimagen,ite_eq_left y,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)] at b
      exact b
    have r := mul_lt_mul_of_pos_right p.1 z
    have s := mul_lt_mul_of_pos_right q.1 z
    exact iff_of_false (by linarith) (by linarith)
  rw [gira,gira,ite_eq_right x,ite_eq_right (mt a.mpr x)]
  by_cases y : fase j≤u
  · exact iff_of_true ((mul_le_of_le_one_left z.le p.2).trans y)
      ((mul_le_of_le_one_left z.le q.2).trans y)
  rw [preimagen,ite_eq_right y,le_div_iff₀ z,le_div_iff₀ z] at b
  exact b

end CodexBAvocetasMoverTodosLosCortesAUnaFechaAnterior
#print axioms CodexBAvocetasMoverTodosLosCortesAUnaFechaAnterior.valida
#print axioms CodexBAvocetasMoverTodosLosCortesAUnaFechaAnterior.avanza
#print axioms CodexBAvocetasMoverTodosLosCortesAUnaFechaAnterior.mismo
