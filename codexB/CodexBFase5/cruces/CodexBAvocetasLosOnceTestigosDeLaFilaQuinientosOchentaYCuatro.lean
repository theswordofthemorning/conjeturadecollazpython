import CodexBAvocetasLosDosCrucesFinalesDelMapaDeCuarentaYCuatro

/- Codex B · R1682 · Avocetas. Se comprueban las once entradas, su rango, los primeros cruces y que cada una desciende en esa fecha. -/
namespace CodexBAvocetasLosOnceTestigosDeLaFilaQuinientosOchentaYCuatro
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasEmpezarDespuesDelMinimo (Firme)
open CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras (Cruza Baja)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite siguiente)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza decide_pesos)
open CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido (Primer Corte mirar correcto verifica primero)
open CodexBAvocetasLosDosCrucesFinalesDelMapaDeCuarentaYCuatro (menor mayor juntos dos)

def once : Finset ℕ := {
  2081751768559,2500922855259,2813538212167,3122627652839,
  7232421807387,8136474533311,12204711799967,13179928405231,
  16272949066623,16680846887871,17024961858663}

theorem cantidad : once.card=11 := by decide +kernel
theorem rango (x : ℕ) (h : x ∈ once) : 1<x ∧ x<2^44 := by
  simp only [once,mem_insert,mem_singleton] at h
  omega

theorem firmas (x : ℕ) (h : x ∈ once) :
    ∃d w y,584<d ∧ d≤688 ∧ y<x ∧ Corte d x w y := by
  simp only [once,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨606,382,1427482763087,by decide,by decide,by decide,
      primero (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨592,373,1427482763087,by decide,by decide,by decide,
      primero (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨589,371,1427482763087,by decide,by decide,by decide,
      primero (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨604,381,2854965526174,by decide,by decide,by decide,
      primero (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨592,373,4128139116208,by decide,by decide,by decide,
      primero (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨589,371,4128139116208,by decide,by decide,by decide,
      primero (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨587,370,8256278232416,by decide,by decide,by decide,
      primero (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨688,434,12075373777289,by decide,by decide,by decide,
      menor⟩
  · exact ⟨589,371,8256278232416,by decide,by decide,by decide,
      primero (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨682,430,12075373777289,by decide,by decide,by decide,
      mayor⟩
  · exact ⟨598,377,12298772550418,by decide,by decide,by decide,
      primero (by decide +kernel) (by decide +kernel)⟩

end CodexBAvocetasLosOnceTestigosDeLaFilaQuinientosOchentaYCuatro
#print axioms CodexBAvocetasLosOnceTestigosDeLaFilaQuinientosOchentaYCuatro.cantidad
#print axioms CodexBAvocetasLosOnceTestigosDeLaFilaQuinientosOchentaYCuatro.rango
#print axioms CodexBAvocetasLosOnceTestigosDeLaFilaQuinientosOchentaYCuatro.firmas
