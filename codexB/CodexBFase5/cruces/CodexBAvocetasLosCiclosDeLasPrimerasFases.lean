import CodexBAvocetasTreintaYTresVueltas

/- Codex B · R1124 · Avocetas. Para los márgenes hasta diez basta revisar los enteros hasta 256. El núcleo certifica por descenso los posibles períodos y obtiene las distancias que están dentro de un ciclo. -/
namespace CodexBAvocetasLosCiclosDeLasPrimerasFases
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

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def desciende (x : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | j+1,y => decide (menos y<x) || desciende x j (menos y)

theorem baja (j y : ℕ) (b : desciende x j y=true) : ∃a, retro a y<x := by
  induction j generalizing y with
  | zero => simp [desciende] at b
  | succ j ih =>
    rw [desciende,Bool.or_eq_true,decide_eq_true_eq] at b
    rcases b with h|h
    · exact ⟨1,by rw [retro,retro];exact h⟩
    obtain ⟨a,f⟩ := ih (menos y) h
    exact ⟨a+1,by rw [retro];exact f⟩

theorem minimos : Minimos 256 33 := by
  have v : ((List.range 257).all fun x=>desciende x 43 x || decide (retro 33 x=x))=true :=
    by decide +kernel
  simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at v
  intro y _ l
  rcases v y (by omega) with g|g
  · exact Or.inl (baja _ _ g)
  exact Or.inr ⟨33,dvd_refl _,g,by decide⟩

def ciclos (N : ℕ) :=
  (List.range (N+1)).filter fun x=>decide (0<x ∧ retro 33 x=x)

theorem quince : ciclos 256=[1,5,7,10,17,25,34,37,41,55,61,68,82,91,136] := by
  decide +kernel

theorem dentro (h : 0<x) (e : EnCiclo x) (b : x≤256) : x∈ciclos 256 := by
  simp only [ciclos,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨by omega,h,comun minimos x (by omega) e⟩

theorem periodo (h : 0<k) (z : 3≤t) (v : t≤10) :
    ∃ H, Periodica k t H (33*vuelta t) :=
  uno (comun minimos) (Nat.pow_le_pow_right (by decide) v) z h

end CodexBAvocetasLosCiclosDeLasPrimerasFases
#print axioms CodexBAvocetasLosCiclosDeLasPrimerasFases.baja
#print axioms CodexBAvocetasLosCiclosDeLasPrimerasFases.minimos
#print axioms CodexBAvocetasLosCiclosDeLasPrimerasFases.quince
#print axioms CodexBAvocetasLosCiclosDeLasPrimerasFases.dentro
#print axioms CodexBAvocetasLosCiclosDeLasPrimerasFases.periodo
