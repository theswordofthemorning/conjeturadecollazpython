import CodexBAvocetasDosAciertosConUnaDistancia

/- Codex B · R1116 · Avocetas. Para k y t fijos, superar el número de errores más el de distancias da una prueba de infinitud. Es equivalente a la existencia de dos fechas concretas. -/
namespace CodexBAvocetasCuantosAciertosObliganARepetir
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

def exitos (k t n : ℕ) :=
  (range n).filter fun d=>k<2^d ∧ tableroK d k t=true
def limite (k t : ℕ) := 3^t+umbral t k*(4*k-1)

theorem cota (h : 0<k) (z : 3≤t) (u : ¬Testigo k t) (n : ℕ) :
    (exitos k t n).card<limite k t := by
  let S := (range n).filter fun d=>tableroK d k t≠fila t d k
  have a : exitos k t n ⊆ marcas k t n ∪ S := by
    intro d l
    obtain ⟨c,_,r⟩ := mem_filter.mp l
    by_cases f : tableroK d k t=fila t d k
    · exact mem_union_left _ (mem_filter.mpr ⟨c,f.symm.trans r⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨c,f⟩)
  exact lt_of_le_of_lt ((card_le_card a).trans (card_union_le _ _))
    (Nat.add_lt_add_of_le_of_lt (pocas u n) (errores h z n))

theorem tantas (u : Tantas k t) (m : ℕ) : ∃n, m≤(exitos k t n).card := by
  induction m with
  | zero => exact ⟨0,by omega⟩
  | succ m ih =>
    obtain ⟨n,b⟩ := ih
    obtain ⟨d,l,r⟩ := u n
    have c : exitos k t n ⊆ exitos k t d :=
      filter_subset_filter _ (range_mono l)
    have a := b.trans (card_le_card c)
    have e : d ∉ exitos k t d := by simp [exitos]
    refine ⟨d+1,?_⟩
    rw [show exitos k t (d+1)=insert d (exitos k t d) by simp [exitos,range_add_one,filter_insert,r],
      card_insert_of_notMem e]
    omega

theorem criterio (h : 0<k) (z : 3≤t) : Tantas k t ↔ Testigo k t := by
  refine ⟨?_,todas h z⟩
  intro u
  obtain ⟨n,a⟩ := tantas u (limite k t)
  exact Classical.byContradiction fun b=>(cota h z b n).not_ge a

theorem por_cantidad (h : 0<k) (z : 3≤t) :
    Tantas k t ↔ ∃n, limite k t≤(exitos k t n).card := by
  refine ⟨fun u=>tantas u _,?_⟩
  rintro ⟨n,a⟩
  exact (criterio h z).mpr (Classical.byContradiction fun b=>(cota h z b n).not_ge a)

end CodexBAvocetasCuantosAciertosObliganARepetir
#print axioms CodexBAvocetasCuantosAciertosObliganARepetir.cota
#print axioms CodexBAvocetasCuantosAciertosObliganARepetir.tantas
#print axioms CodexBAvocetasCuantosAciertosObliganARepetir.criterio
#print axioms CodexBAvocetasCuantosAciertosObliganARepetir.por_cantidad
