import CodexBAvocetasLaPeriodicidadDeLaRespuesta

/- Codex B · R1118 · Avocetas. Con t fijo existe un período común a todas las distancias de partida. Sólo hay que tomar en cuenta ciclos que contienen un entero menor que tres a la t. -/
namespace CodexBAvocetasUnPeriodoParaTodasLasDistancias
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

def EnCiclo (x : ℕ) := ∃r, 0<r ∧ retro r x=x
def Comun (N P : ℕ) := ∀x<N, EnCiclo x → retro P x=x

theorem origen (a r k : ℕ) : Vuelve k a r ↔ retro r (retro a k)=retro a k := by
  rw [Vuelve,(partir ..).1]

theorem multiplo (v : retro r x=x) (n : ℕ) : retro (r*n) x=x := by
  have b : Vuelve x 0 r := by simp only [Vuelve,zero_add,retro,v]
  simpa only [zero_add,retro] using (avanza b n).1

theorem finitos (N : ℕ) : ∃P, 0<P ∧ Comun N P := by
  induction N with
  | zero => exact ⟨1,by decide,fun x h=>by omega⟩
  | succ N ih =>
    obtain ⟨P,h,g⟩ := ih
    by_cases c : EnCiclo N
    · obtain ⟨r,s,u⟩ := c
      refine ⟨P*r,Nat.mul_pos h s,fun x b y=>?_⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ b) with a|a
      · rw [a,mul_comm]
        exact multiplo u P
      exact multiplo (g x a y) r
    refine ⟨P,h,fun x b y=>?_⟩
    have l : x≠N := by rintro rfl;exact c y
    exact g x (by omega) y

theorem desde_ciclo (b : Comun (3^t) P) (f : fila t a k=true) (c : EnCiclo (retro a k)) :
    Vuelve k a P :=
  (origen ..).mpr (b _ (corto f) c)

theorem uno (h : 0<k) (z : 3≤t) (b : Comun (3^t) P) :
    ∃H, Periodica k t H (P*vuelta t) := by
  by_cases u : Tantas k t
  · obtain ⟨a,r,p,e,f⟩ := (criterio h z).mp u
    exact con_vuelta h z (desde_ciclo b f ⟨r,p,(origen ..).mp e⟩)
  obtain ⟨H,l⟩ := ninguna u
  refine ⟨H,fun d v=>⟨(l d v).1,fun m=>?_⟩⟩
  exact (l _ (by omega : H≤d+P*vuelta t*m)).2.trans (l d v).2.symm

theorem universal (z : 3≤t) : ∃P, 0<P ∧ ∀k>0, ∃ H, Periodica k t H P := by
  obtain ⟨P,h,g⟩ := finitos (3^t)
  exact ⟨P*vuelta t,Nat.mul_pos h (vuelta_pos t),fun _ b=>uno b z g⟩

end CodexBAvocetasUnPeriodoParaTodasLasDistancias
#print axioms CodexBAvocetasUnPeriodoParaTodasLasDistancias.origen
#print axioms CodexBAvocetasUnPeriodoParaTodasLasDistancias.multiplo
#print axioms CodexBAvocetasUnPeriodoParaTodasLasDistancias.finitos
#print axioms CodexBAvocetasUnPeriodoParaTodasLasDistancias.desde_ciclo
#print axioms CodexBAvocetasUnPeriodoParaTodasLasDistancias.uno
#print axioms CodexBAvocetasUnPeriodoParaTodasLasDistancias.universal
