import CodexBAvocetasComprobarSoloLosMinimos

/- Codex B · R1123 · Avocetas. El censo de mínimos hasta dos a la 32 permite fijar el mismo período para márgenes de tres a 34. La comprobación del censo queda como hipótesis. -/
namespace CodexBAvocetasTreintaYTresVueltas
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

theorem escoge (b : Comun (N+1) P) (u : 2^t≤4*N) (e : fila t a k=true)
    (g : EnCiclo (retro a k)) : Vuelve k a P := by
  have l := filtro e
  exact (origen ..).mpr (b _ (by omega) g)

theorem uno (b : Comun (N+1) P) (u : 2^t≤4*N) (z : 3≤t) (h : 0<k) :
    ∃H, Periodica k t H (P*vuelta t) := by
  by_cases f : Tantas k t
  · obtain ⟨a,r,p,e,g⟩ := (criterio h z).mp f
    exact con_vuelta h z (escoge b u g ⟨r,p,(origen ..).mp e⟩)
  obtain ⟨H,l⟩ := ninguna f
  refine ⟨H,fun d v=>⟨(l d v).1,fun m=>?_⟩⟩
  exact (l _ (by omega : H≤d+P*vuelta t*m)).2.trans (l d v).2.symm

theorem treinta_tres (b : Minimos (2^32) 33) (z : 3≤t) (v : t≤34) (h : 0<k) :
    ∃ H, Periodica k t H (33*vuelta t) :=
  uno (comun b) (Nat.pow_le_pow_right (by decide) v) z h

theorem comun_hasta (b : Minimos (2^32) 33) (z : 3≤t) (v : t≤34) (h : 0<k) :
    ∃ H, Periodica k t H (33*2^32) := by
  obtain ⟨H,l⟩ := treinta_tres b z v h
  obtain ⟨j,f⟩ := pow_dvd_pow (2 : ℕ) (by omega : t-2≤32)
  refine ⟨H,fun d y=>⟨(l d y).1,fun m=>?_⟩⟩
  rw [f,←mul_assoc 33,mul_assoc (33*2^(t-2))]
  exact (l d y).2 (j*m)

end CodexBAvocetasTreintaYTresVueltas
#print axioms CodexBAvocetasTreintaYTresVueltas.escoge
#print axioms CodexBAvocetasTreintaYTresVueltas.uno
#print axioms CodexBAvocetasTreintaYTresVueltas.treinta_tres
#print axioms CodexBAvocetasTreintaYTresVueltas.comun_hasta
