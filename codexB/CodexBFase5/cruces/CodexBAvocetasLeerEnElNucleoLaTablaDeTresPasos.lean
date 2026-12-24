import CodexBAvocetasLaClaveBastaParaCopiarTodaLaTabla

/- Codex B · R1812 · Avocetas. Para el largo tres bastan treinta y dos candidatos. Se comprueban tanto las admisiones como las exclusiones. -/
namespace CodexBAvocetasLeerEnElNucleoLaTablaDeTresPasos
open Salidas (iterar)
open Reinicios (peso)
open Finset
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase)
open CodexBAvocetasQueHayQueLeerDelPrincipioCuandoYaSeConoceElFinal (guiaLocal Precede)
open CodexBAvocetasUnaSolaEscalaParaTodasLasPerdidasDelFinal (tarifa)
open CodexBAvocetasUnaPreguntaFinitaSobreTodosLosPrincipios (Opcion Lectura)
open CodexBAvocetasLaDistanciaParaEncontrarUnEmpateSoloDependeDelPresupuesto (Ajustable fijo)
open CodexBAvocetasUnaMemoriaDeAjusteQueNoCreceConElFinal (lectura)
open CodexBAvocetasUnaLetraSeparaLosDosCortesQueSeAnaden (letra)
open CodexBAvocetasLasLetrasIdentificanCadaCeldaDeLaParticion (codigo Clave acuerdan)
open CodexBAvocetasLaCuentaDeLasPalabrasDesdeCualquierFecha (Desde palabras)
open CodexBAvocetasLaClaveBastaParaCopiarTodaLaTabla (Tabla misma)
variable {r p q v y : ℕ}

def candidatas (r : ℕ) := (range 32).filter fun v=>
  (∀j : Fin 5,guiaLocal r j.val≤peso j.val v) ∧ fase r*tarifa 4 (guiaLocal r) v≤2/9
def ficha (r : ℕ) := (candidatas r).image fun v=>iterar 2 v%8

theorem coincide (r y : ℕ) : Tabla 3 (r+1) y ↔ y%8∈ficha r := by
  have z : Ajustable 2 (2/9) := fijo (by norm_num)
  change CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto.Admisible
    (r+2) 2 y (2/9) ↔ _
  rw [lectura z (by decide),ficha,mem_image]
  constructor
  · rintro ⟨v,⟨l,e,g⟩,a⟩
    exact ⟨v,mem_filter.mpr ⟨mem_range.mpr l,fun j=>g j.val (by omega),a⟩,e⟩
  rintro ⟨v,t,e⟩
  obtain ⟨l,g,a⟩ := mem_filter.mp t
  exact ⟨v,⟨mem_range.mp l,e,fun j k=>g ⟨j,by omega⟩⟩,a⟩

def muestras : Finset ℕ := {0,1,2,3,4,5,7}

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem primera :
    ficha 0={1,2,6,7} ∧ ficha 1={3,6,7} ∧ ficha 2={1,3,7} ∧
    ficha 3={1,2,3,6,7} ∧ ficha 4={1,3,6,7} ∧
    ficha 5={1,3,4,7} ∧ ficha 7={1,3,4,6,7} := by decide +kernel

end CodexBAvocetasLeerEnElNucleoLaTablaDeTresPasos
#print axioms CodexBAvocetasLeerEnElNucleoLaTablaDeTresPasos.coincide
#print axioms CodexBAvocetasLeerEnElNucleoLaTablaDeTresPasos.primera
