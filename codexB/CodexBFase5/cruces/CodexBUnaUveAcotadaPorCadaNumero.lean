import CodexBDosOrigenesParaCadaUnidad

/- Codex B · R501. Cada unidad ternaria es imagen a tiempo 19 y peso dos de una verdadera V en la fila. El representante de cada clase queda acotado en proporción al número original. -/
namespace CodexBUnaUveAcotadaPorCadaNumero
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBLaPrimeraUveEntreTodosLosDesfases (Comun)
open CodexBElPrecioDeUnCicloDesconocido (Periodico invierte)
open CodexBNingunaPrimeraUveEsPeriodica (adelante previo libre ninguno)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm LlegaA1 llega_a_1_iff Collatz)
open CodexBLaFilaDeLosDieciocho (pico Acierta Desde Repite Arrastra Densa exacto repite arrastra propaga)
open CodexBTodaClaseTieneUnaUveDelOcho (cubre ocho inicio)
open CodexBLaPrimeraUveDeCadaClase (Nueva Elegida SinNueva unica elige igual cero destino)
open CodexBHayTramosLimpiosDeCualquierLargo (Tramo)
open CodexBLaInduccionQueFaltaEnLaFila (Induccion Prolonga sigue)
open CodexBDosHistoriasIgualesUnPasoDistinto (Regla Memoria)
open CodexBDieciochoFormulasParaElArbol (izq der extremos separados)
open CodexBLosDosHijosDeCadaPuntoDelOcho (hijo orden crece regla recupera misma bifurcacion pasa uno)
open CodexBElArbolCompletoConElMismoReloj (nodo indice tiempos clase anida sufijo)
open CodexBLaUveSeLeeEnLaDireccion (Arbol arbol mismo_dibujo)
open CodexBDosOrigenesParaCadaUnidad (enlace menor)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2200000


theorem alguno (p : viajero a) (b h : ℕ) (u : z%3≠0) :
    ∃ n, Acierta a b h n ∧ enlace n z := by
  obtain ⟨l,v,w⟩ := CodexBDosOrigenesParaCadaUnidad.doble u
  by_cases t : Periodico (pico (menor z))
  · refine ⟨_,(exacto p).mpr (fun e=>?_),w⟩
    exact l.ne (CodexBLaEscasezDeClasesNuevas.fila_iny
      (invierte (k:=19) t e (v.1.trans w.1.symm)))
  exact ⟨_,(exacto p).mpr t,v⟩

theorem unidad (n d : ℕ) : iterar d (pico n)%3≠0 := by
  induction d with
  | zero => rw [iterar];unfold pico;omega
  | succ d ih => rw [paso];exact CodexBAUnaHoraTodosLosDestinos.siguiente ih

theorem rango (p : viajero a) (b h z : ℕ) :
    (∃ n, Acierta a b h n ∧ iterar 19 (pico n)=z ∧ peso 19 (pico n)=2) ↔ z%3≠0 := by
  constructor
  · rintro ⟨n,_,rfl,_⟩
    exact unidad n 19
  intro u
  obtain ⟨n,g,f⟩ := alguno p b h u
  exact ⟨n,g,f.1,f.2.1⟩

theorem salida (l : 0<x) : ∃ d, iterar d x%3≠0 ∧ 2*iterar d x≤3*x+1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases t : x%2=0
    · obtain ⟨d,u,w⟩ := ih (x/2) (by omega) (by omega)
      refine ⟨1+d,?_⟩
      rw [sumar 1 d,show iterar 1 x=x/2 by rw [iterar,iterar,T,ite_eq_left t]]
      exact ⟨u,by omega⟩
    refine ⟨1,?_⟩
    rw [iterar,iterar,T,ite_eq_right t]
    omega

theorem arbol_cercano (p : viajero a) (b h : ℕ) (l : 0<x) :
    ∃ n, Identicos x (pico n) ∧ Arbol n ∧ (∀ s, Acierta a b h (nodo n s)) ∧
      9*pico n<2^18*(3*x+1) := by
  obtain ⟨d,u,t⟩ := salida l
  obtain ⟨n,g,v,w,c⟩ := alguno p b h u
  refine ⟨n,(CodexBIdentidad.shortcut ..).mpr ⟨d,19,v.symm⟩,arbol ((exacto p).mp g),
    CodexBElArbolCompletoConElMismoReloj.todas p g,?_⟩
  norm_num at c ⊢
  omega

end CodexBUnaUveAcotadaPorCadaNumero
#print axioms CodexBUnaUveAcotadaPorCadaNumero.alguno
#print axioms CodexBUnaUveAcotadaPorCadaNumero.unidad
#print axioms CodexBUnaUveAcotadaPorCadaNumero.rango
#print axioms CodexBUnaUveAcotadaPorCadaNumero.salida
#print axioms CodexBUnaUveAcotadaPorCadaNumero.arbol_cercano
