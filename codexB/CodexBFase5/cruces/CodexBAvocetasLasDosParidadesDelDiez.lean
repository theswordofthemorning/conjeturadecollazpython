import CodexBAvocetasElegirElPesoEnUnCiclo

/- Codex B · R1127 · Avocetas. El ciclo de cinco, siete y diez aporta dos impares cada tres pasos. Las dos paridades dan aciertos recurrentes en el diez, una en el margen diez y otra en el once. -/
namespace CodexBAvocetasLasDosParidadesDelDiez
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

theorem par (h : 0<k) (l : retro a k=10) (p : cuenta a k%2=0) : Tantas k 10 := by
  let n := (328-cuenta a k%256)/2
  apply elegida (t:=10) (n:=n) (e:=72) h (by decide) l (by decide : 0<3) (by decide +kernel)
  · rw [show cuenta 3 10=2 by decide +kernel]
    change (cuenta a k+n*2)%256=72%256
    unfold n
    omega
  decide +kernel

theorem impar (h : 0<k) (l : retro a k=10) (p : cuenta a k%2=1) : Tantas k 11 := by
  let n := (547-cuenta a k%512)/2
  apply elegida (t:=11) (n:=n) (e:=35) h (by decide) l (by decide : 0<3) (by decide +kernel)
  · rw [show cuenta 3 10=2 by decide +kernel]
    change (cuenta a k+n*2)%512=35%512
    unfold n
    omega
  decide +kernel

theorem cinco (h : 0<k) (g : entra k 5) : Tantas k 11 := by
  obtain ⟨a,l⟩ := g
  have e : retro (a+2) k=10 := by rw [(partir ..).1,l];decide +kernel
  rcases Nat.mod_two_eq_zero_or_one (cuenta (a+2) k) with p|p
  · exact mas (par h e p) (by decide)
  exact impar h e p

end CodexBAvocetasLasDosParidadesDelDiez
#print axioms CodexBAvocetasLasDosParidadesDelDiez.par
#print axioms CodexBAvocetasLasDosParidadesDelDiez.impar
#print axioms CodexBAvocetasLasDosParidadesDelDiez.cinco
