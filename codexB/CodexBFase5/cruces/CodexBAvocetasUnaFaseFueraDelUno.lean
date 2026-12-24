import CodexBAvocetasOncePasosDetectanLosTresCiclos

/- Codex B · R1129 · Avocetas. Entre las distancias cíclicas distintas de uno, al margen diez sólo sirve la distancia diez en la fase 72 módulo 256. -/
namespace CodexBAvocetasUnaFaseFueraDelUno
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

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def control (x : ℕ) :=
  (List.range 256).all fun e=>decide (faseT 10 x e=true ↔ x=10 ∧ e=72)

theorem cuadro : ((ciclos 256).all fun x=>decide (x=1) || control x)=true := by
  rw [quince]
  decide +kernel

theorem fuera (h : 0<k) (c : EnCiclo (retro a k)) (f : fila 10 a k=true)
    (b : retro a k≠1) : retro a k=10 ∧ cuenta a k%256=72 := by
  have l := quince_solo h (by decide) c f
  have z := cuadro
  simp only [control,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at z
  have v := ((z _ l).resolve_left b) (cuenta a k%256) (Nat.mod_lt _ (by decide))
  have u : cuenta a k ≡ cuenta a k%256 [MOD vuelta 10] := (Nat.mod_mod _ 256).symm
  exact v.mp ((coincide (by decide) rfl u).symm.trans f)

theorem otros (h : 0<k) (v : Tantas k 10) :
    entra k 1 ∨ ∃ a, retro a k=10 ∧ cuenta a k%2=0 := by
  obtain ⟨a,r,p,e,f⟩ := (criterio h (by decide)).mp v
  by_cases l : retro a k=1
  · exact Or.inl ⟨a,l⟩
  obtain ⟨b,u⟩ := fuera h ⟨r,p,(origen ..).mp e⟩ f l
  exact Or.inr ⟨a,b,by omega⟩

theorem diez (h : 0<k) :
    Tantas k 10 ↔ entra k 1 ∨ ∃ a, retro a k=10 ∧ cuenta a k%2=0 := by
  refine ⟨otros h,?_⟩
  rintro (g|⟨a,l,p⟩)
  · exact mas (sigue h g) (by decide)
  exact par h l p

end CodexBAvocetasUnaFaseFueraDelUno
#print axioms CodexBAvocetasUnaFaseFueraDelUno.cuadro
#print axioms CodexBAvocetasUnaFaseFueraDelUno.fuera
#print axioms CodexBAvocetasUnaFaseFueraDelUno.otros
#print axioms CodexBAvocetasUnaFaseFueraDelUno.diez
