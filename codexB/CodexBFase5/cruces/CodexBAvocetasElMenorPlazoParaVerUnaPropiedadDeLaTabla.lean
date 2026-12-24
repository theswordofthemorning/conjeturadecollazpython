import CodexBAvocetasUnaListaExactaDeBloquesQueContieneTambienLasAusencias

/- Codex B · R1791 · Avocetas. Una cobertura por intervalos decide cada plazo, y todo fallo se repite arbitrariamente lejos. -/
namespace CodexBAvocetasElMenorPlazoParaVerUnaPropiedadDeLaTabla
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

variable {f : ℚ → X} {g : ℕ → X}

theorem reducido (F : Finset ℚ) (f : ℚ → X) : (catalogo F f).card≤F.card+1 := by
  classical
  unfold catalogo
  exact card_image_le.trans ((card_filter_le ..).trans (card_insert_le ..))

theorem cantidad (F : Finset ℚ) (f : ℚ → X) (H : ℕ) :
    (catalogo (ventanal F H) (secuencia f H)).card≤H*(F.card+1)+1 := by
  exact (reducido ..).trans (Nat.add_le_add_right (cortes_ventana ..) _)

def Visita (B : ℕ) (g : ℕ → X) (P : X → Prop) (H : ℕ) :=
  ∀n,∃j<H,P (g (n+B+j))

theorem comprueba (e : Norma B F f g) (P : X → Prop) (H : ℕ) :
    Visita B g P H ↔ ∀x∈catalogo (ventanal F H) (secuencia f H),∃j : Fin H,P (x j) := by
  constructor
  · intro t x l
    obtain ⟨r,rfl⟩ := (mesa e H x).mpr l
    obtain ⟨j,q,v⟩ := t r
    exact ⟨⟨j,q⟩,v⟩
  intro t n
  obtain ⟨j,q⟩ := t _ (valor (bloques e H) n)
  exact ⟨j.val,j.isLt,q⟩

theorem limite (e : Norma B F f g) (P : X → Prop) :
    (∃H,Visita B g P H) ↔ ∃x∈catalogo F f,P x := by
  constructor
  · rintro ⟨H,t⟩
    obtain ⟨j,_,v⟩ := t 0
    rw [zero_add,add_comm] at v
    exact ⟨_,valor e j,v⟩
  rintro ⟨x,l,p⟩
  obtain ⟨H,t⟩ := retorno e l
  refine ⟨H,fun n=>?_⟩
  obtain ⟨i,u,w,a⟩ := t n
  exact ⟨i-n,by omega,by rwa [show n+B+(i-n)=i+B by omega,a]⟩

theorem falla (e : Norma B F f g) (P : X → Prop) (t : ¬Visita B g P H) :
    ∃K,∀n,∃i,n≤ i ∧ i<n+K ∧ ∀j<H,¬P (g (i+B+j)) := by
  unfold Visita at t
  push Not at t
  obtain ⟨r,v⟩ := t
  obtain ⟨K,u⟩ := retorno (bloques e H) (valor (bloques e H) r)
  refine ⟨K,fun n=>?_⟩
  obtain ⟨i,l,s,h⟩ := u n
  refine ⟨i,l,s,?_⟩
  intro j p
  have z : g (i+B+j)=g (r+B+j) := congrFun h ⟨j,p⟩
  rw [z]
  exact v j p

end CodexBAvocetasElMenorPlazoParaVerUnaPropiedadDeLaTabla
#print axioms CodexBAvocetasElMenorPlazoParaVerUnaPropiedadDeLaTabla.reducido
#print axioms CodexBAvocetasElMenorPlazoParaVerUnaPropiedadDeLaTabla.cantidad
#print axioms CodexBAvocetasElMenorPlazoParaVerUnaPropiedadDeLaTabla.comprueba
#print axioms CodexBAvocetasElMenorPlazoParaVerUnaPropiedadDeLaTabla.limite
#print axioms CodexBAvocetasElMenorPlazoParaVerUnaPropiedadDeLaTabla.falla
