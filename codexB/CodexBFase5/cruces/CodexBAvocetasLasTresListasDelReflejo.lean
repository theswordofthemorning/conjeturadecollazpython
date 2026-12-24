import CodexBAvocetasLosCiclosDeLasPrimerasFases

/- Codex B · R1125 · Avocetas. Para once pasos sólo se necesitan los enteros hasta 512. En un ciclo sólo es posible acertar pasando por una de tres listas concretas. -/
namespace CodexBAvocetasLasTresListasDelReflejo
open Salidas (iterar)
open CodexBAvocetasReflejo (menos retro vivo)
open CodexBAvocetasPesoReflejado (cuenta)
open CodexBAvocetasLevantarElReflejo (partir)
open CodexBAvocetasLasDosEscalasDelReflejo (escala)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (ramas lista)
open CodexBAvocetasTodoElRelojEnLaLlegada (tableroK)
open CodexBAvocetasLaTablaDelBordeDerecho (tabla muestra fila equivale estable)
open CodexBAvocetasLaVueltaDelTresEntrePotenciasDeDos (vuelta fase vuelve)
open CodexBAvocetasLaVueltaDeUnaDistancia (Vuelve avanza vuelta_pos restaura repite)
open CodexBAvocetasDosAciertosConUnaDistancia (Testigo Tantas marcas corto orden pocas todas)
open CodexBAvocetasCuantosAciertosObliganARepetir (criterio exitos limite por_cantidad)
open CodexBAvocetasLaPeriodicidadDeLaRespuesta (Periodica con_vuelta ninguna periodica)
open CodexBAvocetasUnPeriodoParaTodasLasDistancias (EnCiclo Comun origen multiplo finitos desde_ciclo universal)
open CodexBAvocetasElCuartoDeLaEscalaBinaria (filtro)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
attribute [local irreducible] CodexBAvocetasReflejo.retro CodexBAvocetasPesoReflejado.cuenta
variable {a b c d e h i j k l m n p q r s t u v w x y z H W L M N P : ℕ}
open CodexBAvocetasComprobarSoloLosMinimos (Minimos conmuta pertenece retrocede cero comun)
open CodexBAvocetasTreintaYTresVueltas (escoge uno)
open CodexBAvocetasLosCiclosDeLasPrimerasFases (desciende baja minimos ciclos quince dentro)
open CodexBAvocetasDecision (acierta)
open CodexBAvocetasElBordeVuelveEnUnMapaFinito (extremo)
open CodexBAvocetasDesdeLaTerceraAltura (siete_desde ocho_desde nueve_desde)

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem hasta : Minimos 512 33 := by
  have v : ((List.range 513).all fun x=>desciende x 50 x || decide (retro 33 x=x))=true :=
    by decide +kernel
  simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at v
  intro y _ l
  rcases v y (by omega) with g|g
  · exact Or.inl (baja _ _ g)
  exact Or.inr ⟨33,dvd_refl _,g,by decide⟩

def entra (k x : ℕ) := ∃d, retro d k=x
def Tres (k : ℕ) := entra k 1 ∨ entra k 5 ∨ entra k 17

theorem lista : ciclos 512=ciclos 256 := by decide +kernel

theorem quince_solo (h : 0<k) (z : t≤11) (c : EnCiclo (retro a k))
    (f : fila t a k=true) : retro a k∈ciclos 256 := by
  have b := filtro f
  have l : 2^t≤2048 := Nat.pow_le_pow_right (by decide) z
  rw [←lista]
  simp only [ciclos,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨by omega,vivo h _,comun hasta _ (by omega) c⟩

theorem entrada (l : retro a k∈ciclos 256) : Tres k := by
  have v : ((ciclos 256).all fun x=>(List.range 11).any fun j=>
      decide (retro j x=1 ∨ retro j x=5 ∨ retro j x=17))=true := by decide +kernel
  simp only [List.all_eq_true,List.any_eq_true,List.mem_range,decide_eq_true_eq] at v
  obtain ⟨j,_,b⟩ := v _ l
  rw [←(partir ..).1] at b
  rcases b with u|u|u
  · exact Or.inl ⟨a+j,u⟩
  · exact Or.inr (Or.inl ⟨a+j,u⟩)
  exact Or.inr (Or.inr ⟨a+j,u⟩)

theorem necesaria (h : 0<k) (z : 3≤t) (l : t≤11) (b : Tantas k t) : Tres k := by
  obtain ⟨a,r,p,e,f⟩ := (criterio h z).mp b
  exact entrada (quince_solo h l ⟨r,p,(origen ..).mp e⟩ f)

end CodexBAvocetasLasTresListasDelReflejo
#print axioms CodexBAvocetasLasTresListasDelReflejo.hasta
#print axioms CodexBAvocetasLasTresListasDelReflejo.lista
#print axioms CodexBAvocetasLasTresListasDelReflejo.quince_solo
#print axioms CodexBAvocetasLasTresListasDelReflejo.entrada
#print axioms CodexBAvocetasLasTresListasDelReflejo.necesaria
