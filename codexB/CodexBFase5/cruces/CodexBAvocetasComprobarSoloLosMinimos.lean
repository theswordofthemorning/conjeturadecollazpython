import CodexBAvocetasElCuartoDeLaEscalaBinaria

/- Codex B · R1122 · Avocetas. Para fijar el período basta probar que cada entero positivo hasta un límite baja o regresa a sí mismo después de un divisor del período. -/
namespace CodexBAvocetasComprobarSoloLosMinimos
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

def Minimos (N P : ℕ) := ∀ x, 0<x → x≤N →
    (∃j, retro j x<x) ∨ (∃r, r∣P ∧ retro r x=x ∧ 0<r)

theorem conmuta (a b x : ℕ) : retro a (retro b x)=retro b (retro a x) := by
  rw [←(partir b a x).1,add_comm, (partir a b x).1]

theorem pertenece (h : EnCiclo x) (j : ℕ) : EnCiclo (retro j x) := by
  obtain ⟨r,g,f⟩ := h
  exact ⟨r,g,by rw [conmuta,f]⟩

theorem retrocede (h : EnCiclo x) (u : retro P (retro j x)=retro j x) : retro P x=x := by
  obtain ⟨r,g,f⟩ := h
  have e : j≤r*j := Nat.le_mul_of_pos_left _ g
  have c : retro (r*j-j) (retro j x)=x := by
    rw [←(partir j (r*j-j) x).1,Nat.add_sub_of_le e,multiplo f]
  calc
    _ = retro P (retro (r*j-j) (retro j x)) := by rw [c]
    _ = _ := by rw [conmuta P,u,c]

theorem cero (p : ℕ) : retro p 0=0 := by
  induction p with
  | zero => rw [retro]
  | succ p ih => rw [retro,show menos 0=0 by decide,ih]

theorem comun (b : Minimos N P) : Comun (N+1) P := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro l h
    by_cases e : x=0
    · rw [e,cero]
    rcases b x (by omega) (by omega) with ⟨j,r⟩|⟨r,⟨m,f⟩,v,_⟩
    · exact retrocede h (ih _ r (by omega) (pertenece h j))
    rw [f]
    exact multiplo v m

end CodexBAvocetasComprobarSoloLosMinimos
#print axioms CodexBAvocetasComprobarSoloLosMinimos.conmuta
#print axioms CodexBAvocetasComprobarSoloLosMinimos.pertenece
#print axioms CodexBAvocetasComprobarSoloLosMinimos.retrocede
#print axioms CodexBAvocetasComprobarSoloLosMinimos.cero
#print axioms CodexBAvocetasComprobarSoloLosMinimos.comun
