import CodexBAvocetasCuantosAciertosObliganARepetir

/- Codex B · R1117 · Avocetas. En toda distancia fija al borde derecho y con al menos tres pasos extra la respuesta acaba siendo periódica, sin suponer que el mapa reflejado alcance un ciclo. -/
namespace CodexBAvocetasLaPeriodicidadDeLaRespuesta
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasReflejo (menos retro vivo simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLevantarElReflejo (partir)
open CodexBAvocetasDosRazones (pocos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
attribute [local irreducible] CodexBAvocetasReflejo.retro CodexBAvocetasPesoReflejado.cuenta
variable {a b c d e h i j k l m n p q r s t u v w x y z H W L M N P : ℕ}
open CodexBAvocetasLasDosEscalasDelReflejo (escala pos tope sube techo cae suelo mitad)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas Cuatro izq der)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (ramas lista prefijo corte valor extra adicion)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
variable {A B D E F G J K Q R U V X : ℕ}
open CodexBAvocetasElPrecioDeUnRelojAnterior (separa grande gasto)
open CodexBAvocetasElPocoCrecimientoDeUnaVisita (coste umbral tiempo lento grande_umbral)
open CodexBAvocetasNingunRelojAntesDelCorte (Alta alta espacio previo)
open CodexBAvocetasTrasladarLasDosReuniones (cambia lee)
open CodexBAvocetasTodoElRelojEnLaLlegada (tableroK cita acierto margen)
open CodexBAvocetasLasDosCifrasDelReloj (factor resto cabe completa salida cotas cruza)
open CodexBAvocetasUnRepresentantePorResiduo (igual)
open CodexBAvocetasLaDistanciaQuePermiteUnaCita (separa necesaria corta)
open CodexBAvocetasLaSegundaCoordenadaDeLaTabla (reuniones)
open CodexBAvocetasLasAlturasDePocoCrecimiento (bajas cuenta_bajas)
open Finset
open CodexBAvocetasLaTablaDelBordeDerecho (muestra tabla fila grande residuo finito equivale positivo errores estable)
open CodexBAvocetasLaVueltaDelTresEntrePotenciasDeDos (vuelta fase vuelve)
open CodexBAvocetasLaVueltaDeUnaDistancia (Vuelve avanza vuelta_pos restaura repite)
open CodexBAvocetasDosAciertosConUnaDistancia (Testigo Tantas marcas corto orden pocas todas)
open CodexBAvocetasCuantosAciertosObliganARepetir (criterio exitos limite por_cantidad)

def Periodica (k t H P : ℕ) :=
  ∀ d≥H, k<2^d ∧ ∀m, tableroK (d+P*m) k t=tableroK d k t

theorem con_vuelta (h : 0<k) (z : 3≤t) (g : Vuelve k a r) :
    ∃ H, Periodica k t H (r*vuelta t) := by
  obtain ⟨B,l⟩ := estable h z
  refine ⟨B+k+a,fun d u=>⟨lt_of_le_of_lt (by omega : k≤d) Nat.lt_two_pow_self,fun m=>?_⟩⟩
  apply Bool.eq_iff_iff.mpr
  rw [l _ (by omega),l d (by omega),repite g z (by omega)]

theorem ninguna (h : ¬Tantas k t) :
    ∃ H, ∀d≥H, k<2^d ∧ tableroK d k t=false := by
  unfold Tantas at h
  push Not at h
  obtain ⟨a,r⟩ := h
  refine ⟨a+k,fun d l=>?_⟩
  have v : k<2^d := lt_of_le_of_lt (by omega : k≤d) Nat.lt_two_pow_self
  exact ⟨v,Bool.eq_false_iff.mpr (r d (by omega) v)⟩

theorem periodica (h : 0<k) (z : 3≤t) :
    ∃ H P, 0<P ∧ Periodica k t H P := by
  by_cases u : Tantas k t
  · obtain ⟨a,r,p,e,_⟩ := (criterio h z).mp u
    obtain ⟨H,l⟩ := con_vuelta h z e
    exact ⟨H,r*vuelta t,Nat.mul_pos p (vuelta_pos t),l⟩
  obtain ⟨H,l⟩ := ninguna u
  exact ⟨H,1,by decide,fun d v=>⟨(l d v).1,fun m=> (l _ (by omega : H≤d+1*m)).2.trans
    (l d v).2.symm⟩⟩

theorem racha (h : 0<k) (z : 3≤t) :
    Tantas k t ↔ ∃ a P, 0<P ∧ k<2^a ∧ ∀m, tableroK (a+P*m) k t=true := by
  constructor
  · intro g
    obtain ⟨H,P,p,l⟩ := periodica h z
    obtain ⟨a,r,b,u⟩ := g H
    exact ⟨a,P,p,b,fun m=>((l a r).2 m).trans u⟩
  rintro ⟨a,P,p,b,u⟩ H
  have v := Nat.le_mul_of_pos_left H p
  exact ⟨a+P*H,by omega,lt_of_lt_of_le b
    (Nat.pow_le_pow_right (by decide) (by omega)),u H⟩

end CodexBAvocetasLaPeriodicidadDeLaRespuesta
#print axioms CodexBAvocetasLaPeriodicidadDeLaRespuesta.con_vuelta
#print axioms CodexBAvocetasLaPeriodicidadDeLaRespuesta.ninguna
#print axioms CodexBAvocetasLaPeriodicidadDeLaRespuesta.periodica
#print axioms CodexBAvocetasLaPeriodicidadDeLaRespuesta.racha
