import CodexBAvocetasDeSieteANuevePasos

/- Codex B · R1131 · Avocetas. La distancia 17 exige once pasos extra para obtener infinitas reuniones. Un margen fijo menor nunca cubre a la vez los tres ciclos. -/
namespace CodexBAvocetasOnceEsElPrimerMargenComun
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
open CodexBAvocetasDeSieteANuevePasos (ocho nueve)

theorem siempre (d : ℕ) : retro d 17≠1 ∧ retro d 17≠10 := by
  have f : ((List.range 11).all fun j=>decide (retro j 17≠1 ∧ retro j 17≠10))=true :=
    by decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at f
  have e : retro (11*(d/11)) 17=17 := multiplo (by decide +kernel : retro 11 17=17) _
  have z : retro d 17=retro (d%11) 17 := by
    conv => lhs; rw [←Nat.mod_add_div d 11,add_comm,(partir ..).1,e]
  rw [z]
  exact f _ (Nat.mod_lt _ (by decide))

theorem diecisiete : Tantas 17 t ↔ 11≤t := by
  constructor
  · intro f
    by_contra! v
    rcases (diez (by decide : 0<17)).mp (mas f (by omega)) with ⟨a,u⟩|⟨a,u,_⟩
    · exact (siempre a).1 u
    exact (siempre a).2 u
  intro z
  exact mas ((once (by decide : 0<17)).mpr (Or.inr (Or.inr ⟨0,by rw [retro]⟩))) z

theorem comun (u : t≤11) : (∀k>0, Tres k → Tantas k t) ↔ t=11 := by
  constructor
  · intro g
    have z := diecisiete.mp (g 17 (by decide) (Or.inr (Or.inr ⟨0,by rw [retro]⟩)))
    omega
  rintro rfl k h
  exact (once h).mpr

theorem todos (h : 0<k) (t : ℕ) : ∃ H P, 0<P ∧ Periodica k t H P := by
  rcases lt_or_ge t 3 with u|u
  · obtain ⟨H,l⟩ := CodexBAvocetasLaPeriodicidadDeLaRespuesta.ninguna
      (CodexBAvocetasDeSieteANuevePasos.ninguna h (by omega : t≤7))
    exact ⟨H,1,by decide,fun d v=>⟨(l d v).1,fun m=>
      (l _ (by omega : H≤d+1*m)).2.trans (l d v).2.symm⟩⟩
  exact periodica h u

end CodexBAvocetasOnceEsElPrimerMargenComun
#print axioms CodexBAvocetasOnceEsElPrimerMargenComun.siempre
#print axioms CodexBAvocetasOnceEsElPrimerMargenComun.diecisiete
#print axioms CodexBAvocetasOnceEsElPrimerMargenComun.comun
#print axioms CodexBAvocetasOnceEsElPrimerMargenComun.todos
