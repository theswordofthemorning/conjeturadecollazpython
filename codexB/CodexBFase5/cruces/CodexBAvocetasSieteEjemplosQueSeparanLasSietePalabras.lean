import CodexBAvocetasLeerEnElNucleoLaTablaDeTresPasos

/- Codex B · R1813 · Avocetas. Las siete tablas de tres pasos se distinguen y no queda ningún código sin muestra. -/
namespace CodexBAvocetasSieteEjemplosQueSeparanLasSietePalabras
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
open CodexBAvocetasLeerEnElNucleoLaTablaDeTresPasos (candidatas ficha coincide muestras primera)

theorem corta (m : y∈ficha r) : y<8 := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp m
  exact Nat.mod_lt _ (by decide)

theorem igual_ficha (u : Tabla 3 (p+1)=Tabla 3 (q+1)) : ficha p=ficha q := by
  ext y
  by_cases v : y<8
  · have w := coincide p y
    have t := coincide q y
    rw [u,Nat.mod_eq_of_lt v] at w
    rw [Nat.mod_eq_of_lt v] at t
    exact w.symm.trans t
  exact iff_of_false (mt corta v) (mt corta v)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 6000 in
theorem siete : Set.InjOn ficha (↑muestras : Set ℕ) := by
  apply card_image_iff.mp
  obtain ⟨a,b,c,d,e,f,g⟩ := primera
  simp only [muestras,image_insert,image_singleton,a,b,c,d,e,f,g]
  decide +kernel

theorem cubre (t : 0<p) : ∃r∈muestras,Clave 3 (r+1) p := by
  classical
  let f := fun r=>codigo 3 (r+1)
  have u : Set.InjOn f (↑muestras : Set ℕ) := by
    intro i a j b e
    exact siete a b (igual_ficha (misma (by omega) (by omega) (by decide) (acuerdan.mpr e)))
  have l : (↑(muestras.image f) : Set (Fin 3 → ℕ)) ⊆ Desde 1 (codigo 3) := by
    intro x m
    obtain ⟨r,_,rfl⟩ := mem_image.mp m
    exact ⟨r+1,by omega,rfl⟩
  have g := Set.eq_of_subset_of_ncard_le l (by
    rw [Set.ncard_coe_finset,card_image_of_injOn u,palabras]
    decide +kernel) (Set.finite_of_ncard_pos (by rw [palabras];decide))
  have k : codigo 3 p∈Desde 1 (codigo 3) := ⟨p,t,rfl⟩
  rw [←g] at k
  obtain ⟨r,a,b⟩ := mem_image.mp k
  exact ⟨r,a,acuerdan.mpr b⟩

theorem identifica (l : 0<p) (r : 0<q) (e : Tabla 3 p=Tabla 3 q) : Clave 3 p q := by
  obtain ⟨i,a,b⟩ := cubre l
  obtain ⟨j,s,t⟩ := cubre r
  have f := misma (by omega) l (by decide) b
  have g := misma (by omega) r (by decide) t
  have h : i=j := siete a s (igual_ficha (f.trans (e.trans g.symm)))
  subst j
  exact acuerdan.mpr ((acuerdan.mp b).symm.trans (acuerdan.mp t))

end CodexBAvocetasSieteEjemplosQueSeparanLasSietePalabras
#print axioms CodexBAvocetasSieteEjemplosQueSeparanLasSietePalabras.corta
#print axioms CodexBAvocetasSieteEjemplosQueSeparanLasSietePalabras.igual_ficha
#print axioms CodexBAvocetasSieteEjemplosQueSeparanLasSietePalabras.siete
#print axioms CodexBAvocetasSieteEjemplosQueSeparanLasSietePalabras.cubre
#print axioms CodexBAvocetasSieteEjemplosQueSeparanLasSietePalabras.identifica
