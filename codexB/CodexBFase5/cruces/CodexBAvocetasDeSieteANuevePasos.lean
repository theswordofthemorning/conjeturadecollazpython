import CodexBAvocetasUnaFaseFueraDelUno

/- Codex B · R1130 · Avocetas. En ocho y en nueve el acierto recurrente equivale a entrar en uno. Hasta siete sólo se dan aciertos aislados a distancia fija. -/
namespace CodexBAvocetasDeSieteANuevePasos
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
open CodexBAvocetasLasTresListasDelReflejo (entra Tres quince_solo)
open CodexBAvocetasElegirElPesoEnUnCiclo (faseT coincide elegida mas sigue)
open CodexBAvocetasLasDosParidadesDelDiez (cinco par impar)
open CodexBAvocetasOncePasosDetectanLosTresCiclos (once)
open CodexBAvocetasUnaFaseFueraDelUno (fuera diez)

theorem sube (l : s≤t) (f : fila s a k=true) : fila t a k=true := by
  let x := retro a k
  let m := muestra t x (escala a k%2^t)
  have v : 3^t*(x+1)≤m := CodexBAvocetasLaTablaDelBordeDerecho.grande ..
  have j : 3^s*(x+1)≤m :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l)).trans v
  have u : escala a k ≡ m [MOD 2^t] := CodexBAvocetasLaTablaDelBordeDerecho.residuo ..
  have e : escala a k%2^s=m%2^s := Nat.ModEq.of_dvd (pow_dvd_pow _ l) u
  change tabla s x (escala a k%2^s)=true at f
  rw [e,←CodexBAvocetasLaTablaDelBordeDerecho.finito j] at f
  change tabla t x (escala a k%2^t)=true
  rw [show escala a k%2^t=m%2^t from u,←CodexBAvocetasLaTablaDelBordeDerecho.finito v]
  exact CodexBAvocetasTransportarLosCuatroRelojes.mas f l

theorem solo (h : 0<k) (c : EnCiclo (retro a k)) (f : fila 9 a k=true) : retro a k=1 := by
  by_contra b
  obtain ⟨l,u⟩ := fuera h c (sube (by decide) f) b
  have v : cuenta a k ≡ 72 [MOD vuelta 9] := by
    change cuenta a k%128=72%128
    omega
  exact (show faseT 9 10 72≠true by decide +kernel) ((coincide (by decide) l v).symm.trans f)

theorem nueve (h : 0<k) : Tantas k 9 ↔ entra k 1 := by
  refine ⟨?_,fun u=>mas (sigue h u) (by decide)⟩
  intro u
  obtain ⟨a,r,p,e,b⟩ := (criterio h (by decide)).mp u
  exact ⟨a,solo h ⟨r,p,(origen ..).mp e⟩ b⟩

theorem ocho (h : 0<k) : Tantas k 8 ↔ entra k 1 :=
  ⟨fun u=>(nueve h).mp (mas u (by decide)),sigue h⟩

theorem ninguna (h : 0<k) (u : t≤7) : ¬Tantas k t := by
  intro r
  obtain ⟨a,n,p,e,f⟩ := (criterio h (by decide : 3≤7)).mp (mas r u)
  have l := solo h ⟨n,p,(origen ..).mp e⟩ (sube (by decide) f)
  have v : ((List.range 32).all fun j=>decide (faseT 7 1 j≠true))=true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at v
  have z : cuenta a k ≡ cuenta a k%32 [MOD vuelta 7] := (Nat.mod_mod ..).symm
  exact v _ (Nat.mod_lt _ (by decide)) ((coincide (by decide) l z).symm.trans f)

end CodexBAvocetasDeSieteANuevePasos
#print axioms CodexBAvocetasDeSieteANuevePasos.sube
#print axioms CodexBAvocetasDeSieteANuevePasos.solo
#print axioms CodexBAvocetasDeSieteANuevePasos.nueve
#print axioms CodexBAvocetasDeSieteANuevePasos.ocho
#print axioms CodexBAvocetasDeSieteANuevePasos.ninguna
