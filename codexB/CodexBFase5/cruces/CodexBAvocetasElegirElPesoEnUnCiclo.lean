import CodexBAvocetasLasTresListasDelReflejo

/- Codex B · R1126 · Avocetas. Para volver a acertar basta poder ajustar el peso en las vueltas de un ciclo hasta una fase aceptada por la tabla. -/
namespace CodexBAvocetasElegirElPesoEnUnCiclo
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

def faseT (t x e : ℕ) := tabla t x (3^e%2^t)

theorem coincide (z : 3≤t) (l : retro a k=x) (u : cuenta a k ≡ e [MOD vuelta t]) :
    fila t a k=faseT t x e := by
  have c : 3^cuenta a k%2^t=3^e%2^t := fase z u
  unfold fila faseT escala
  rw [l,c]

theorem elegida (h : 0<k) (z : 3≤t) (l : retro a k=x) (p : 0<r)
    (v : retro r x=x) (u : cuenta a k+n*cuenta r x ≡ e [MOD vuelta t])
    (b : faseT t x e=true) : Tantas k t := by
  have g : Vuelve k a r := (origen ..).mpr (by rw [l,v])
  have c := avanza g n
  rw [l] at c
  have y : Vuelve k (a+r*n) r := (origen ..).mpr (by rw [c.1,v])
  exact (criterio h z).mpr ⟨a+r*n,r,p,y,
    (coincide z c.1 (by rw [c.2];exact u : cuenta (a+r*n) k ≡ e [MOD vuelta t])).trans b⟩

theorem mas (g : Tantas k s) (b : s≤t) : Tantas k t := by
  intro H
  obtain ⟨d,a,l,r⟩ := g H
  exact ⟨d,a,l,CodexBAvocetasTransportarLosCuatroRelojes.mas r (by omega)⟩

theorem sigue (h : 0<k) (g : entra k 1) : Tantas k 8 := by
  obtain ⟨a,l⟩ := g
  let n := 94-cuenta a k%64
  apply elegida (t:=8) (e:=30) (n:=n) h (by decide) l (by decide : 0<1) (by decide +kernel)
  · rw [show cuenta 1 1=1 by decide +kernel]
    change (cuenta a k+n*1)%64=30%64
    unfold n
    omega
  decide +kernel

end CodexBAvocetasElegirElPesoEnUnCiclo
#print axioms CodexBAvocetasElegirElPesoEnUnCiclo.coincide
#print axioms CodexBAvocetasElegirElPesoEnUnCiclo.elegida
#print axioms CodexBAvocetasElegirElPesoEnUnCiclo.mas
#print axioms CodexBAvocetasElegirElPesoEnUnCiclo.sigue
