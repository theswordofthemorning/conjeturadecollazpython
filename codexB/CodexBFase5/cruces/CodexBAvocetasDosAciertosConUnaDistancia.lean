import CodexBAvocetasLaVueltaDeUnaDistancia

/- Codex B · R1115 · Avocetas. Se certifican infinitos aciertos exhibiendo una fecha donde la tabla acierta y la distancia vuelve después. Si esto falla la tabla sólo acierta un número explícito de veces. -/
namespace CodexBAvocetasDosAciertosConUnaDistancia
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

def Testigo (k t : ℕ) := ∃ a r, 0<r ∧ Vuelve k a r ∧ fila t a k=true
def Tantas (k t : ℕ) := ∀ H, ∃ d≥H, k<2^d ∧ tableroK d k t=true
def marcas (k t n : ℕ) := (range n).filter fun d=>fila t d k=true

theorem corto (e : fila t a k=true) : retro a k<3^t :=
  by
    simp only [fila,tabla,Bool.and_eq_true,decide_eq_true_eq] at e
    exact e.1

theorem orden (h : ¬Testigo k t) (b : fila t a k=true) (e : retro a k=retro d k) :
    d≤a := by
  by_contra! u
  obtain ⟨r,f⟩ := Nat.exists_eq_add_of_le u.le
  exact h ⟨a,r,by omega,by unfold Vuelve;rw [←f,e],b⟩

theorem pocas (h : ¬Testigo k t) (n : ℕ) : (marcas k t n).card≤3^t := by
  let f := fun d=>retro d k
  have b : (marcas k t n).card≤(range (3^t)).card := by
    apply card_le_card_of_injOn f
    · exact fun d e=>mem_range.mpr (corto (mem_filter.mp e).2)
    intro a l d r e
    exact Nat.le_antisymm (orden h (mem_filter.mp r).2 (Eq.symm e))
      (orden h (mem_filter.mp l).2 e)
  simpa only [card_range] using b

theorem todas (h : 0<k) (z : 3≤t) (v : Testigo k t) : Tantas k t := by
  obtain ⟨a,r,p,e,b⟩ := v
  obtain ⟨H,l⟩ := estable h z
  intro B
  let m := B+H+k
  let d := a+r*vuelta t*m
  have c := Nat.le_mul_of_pos_left m (Nat.mul_pos p (vuelta_pos t))
  have u : B+H+k≤d := by unfold d;exact c.trans (Nat.le_add_left ..)
  refine ⟨d,by omega,lt_of_le_of_lt (by omega : k≤d) (Nat.lt_two_pow_self),?_⟩
  exact (l d (by omega)).mpr ((repite e z le_rfl m).trans b)

end CodexBAvocetasDosAciertosConUnaDistancia
#print axioms CodexBAvocetasDosAciertosConUnaDistancia.corto
#print axioms CodexBAvocetasDosAciertosConUnaDistancia.orden
#print axioms CodexBAvocetasDosAciertosConUnaDistancia.pocas
#print axioms CodexBAvocetasDosAciertosConUnaDistancia.todas
