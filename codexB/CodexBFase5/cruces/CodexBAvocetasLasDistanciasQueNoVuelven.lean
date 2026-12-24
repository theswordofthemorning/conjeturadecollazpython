import CodexBAvocetasUnPeriodoParaTodasLasDistancias

/- Codex B · R1119 · Avocetas. Antes de una posible vuelta sólo hay una visita a cada distancia pequeña. Los aciertos de la tabla que no se reproducen comparten una cota independiente de la entrada. -/
namespace CodexBAvocetasLasDistanciasQueNoVuelven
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
open CodexBAvocetasLaPeriodicidadDeLaRespuesta (Periodica con_vuelta ninguna periodica)
open CodexBAvocetasUnPeriodoParaTodasLasDistancias (EnCiclo Comun origen multiplo finitos desde_ciclo universal)

def Unica (k t a : ℕ) := retro a k<3^t ∧ ¬EnCiclo (retro a k)

theorem ordenada (f : Unica k t a) (e : retro a k=retro d k) : d≤a := by
  by_contra! u
  obtain ⟨r,l⟩ := Nat.exists_eq_add_of_le u.le
  exact f.2 ⟨r,by omega,(origen ..).mp (by unfold Vuelve;rw [←l,e])⟩

theorem cantidad (k t n : ℕ) (S : Finset ℕ) (l : ∀d∈S, d<n ∧ Unica k t d) :
    S.card≤3^t := by
  have b : S.card≤(range (3^t)).card := by
    apply card_le_card_of_injOn (fun d=>retro d k)
    · exact fun d e=>mem_range.mpr (l d e).2.1
    intro a u d v e
    exact Nat.le_antisymm (ordenada (l d v).2 (Eq.symm e)) (ordenada (l a u).2 e)
  simpa only [card_range] using b

theorem salvo (b : Comun (3^t) P) (z : 3≤t) (g : ¬Unica k t d) (v : fila t d k=true)
    (m : ℕ) : fila t (d+P*vuelta t*m) k=true := by
  have c : EnCiclo (retro d k) := by
    by_contra e
    exact g ⟨corto v,e⟩
  exact (repite (desde_ciclo b v c) z le_rfl m).trans v

theorem ya_repite (b : Comun (3^t) P)
    (u : 3^t<(marcas k t n).card) : Vuelve k n P := by
  have w : ∃d∈marcas k t n, ¬Unica k t d := by
    by_contra! x
    exact u.not_ge (cantidad k t n _ (fun d h=>⟨mem_range.mp (mem_filter.mp h).1,x d h⟩))
  obtain ⟨d,l,e⟩ := w
  obtain ⟨a,v⟩ := mem_filter.mp l
  have c : EnCiclo (retro d k) := by
    by_contra y
    exact e ⟨corto v,y⟩
  have r := desde_ciclo b v c
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (mem_range.mp a).le
  unfold Vuelve
  rw [add_right_comm,(partir (d+P) j k).1,(partir d j k).1,r]

end CodexBAvocetasLasDistanciasQueNoVuelven
#print axioms CodexBAvocetasLasDistanciasQueNoVuelven.ordenada
#print axioms CodexBAvocetasLasDistanciasQueNoVuelven.cantidad
#print axioms CodexBAvocetasLasDistanciasQueNoVuelven.salvo
#print axioms CodexBAvocetasLasDistanciasQueNoVuelven.ya_repite
