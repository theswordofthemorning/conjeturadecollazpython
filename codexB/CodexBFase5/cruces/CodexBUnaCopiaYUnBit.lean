import CodexBCuantasFalsasAlarmasEnTotal

/- Codex B · R360. En una palabra duplicada, dos ventanas iguales dan un giro de a lo sumo media vuelta. Una copia y el bit de ruptura producen una nueva palabra primitiva. -/
namespace CodexBUnaCopiaYUnBit
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBLaDistanciaEntreCambios (intervalo)
open CodexBElSiguienteSegundoIndice (orden otra salto basico crece)
open CodexBTresBloquesDobles (Doble gira)
open CodexBGirarAdelantaLaPareja (desde doble no_gira)
open CodexBFibonacciEnLasPrimerasParejas (Banda Escala tres dos)
open CodexBPrimerAnchoSinRepetidos (Separa)
open CodexBUnaSolaParejaAdelanta (existe)
open CodexBElInicioDeCadaCambio (Cambio aparece cambia exactamente comienzo)
open Finset Classical
open CodexBCuantasParejasTomaUnaSemilla (posicion cuadrado lista cambios)
open CodexBLongitudDeUnaCopia (por_fecha copia)
open CodexBDosBloquesDeParidad (criterio)
open CodexBLaUltimaAlarmaAparente (tope fin ultima limpio)
open CodexBCuantasParejasTomaUnaSemilla (primer)
open CodexBElInicioDeCadaCambio (unica)
open CodexBElPeriodoBreveDelCentro (Cerca Tramo copia_a diferentes paso comun empuja)
open CodexBLaFronteraIzquierda (anterior solo_una ultimo dos_juntas)
open CodexBCuatroConIndicePequeno (Cortas Buena cuatro a_lo_sumo_dos)
open CodexBElPeriodoLlegaAlSegundo (pasa quedan)
open CodexBElCuartoObligaAGirar (descarta)
open CodexBCuatroEnUnaFranjaDeCambios (franja cardinal_dos)
open CodexBLogaritmoDeLosCambios (avanza tramos dobla logaritmo)
open CodexBUnaListaDeTodosLosCambios (finReal aparentes aparente final)
open CodexBCuantasFalsasAlarmasEnTotal (limite cuenta total separacion)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b u v h g d N B : ℕ}
set_option maxHeartbeats 2150000

def Primitiva (s : ℕ → ℕ) (p : ℕ) :=
  0<p ∧ ∀ d, 0<d → 2*d≤p → ¬∀ i<p, s i=s (d+i)

theorem giro (a : Doble s p) (g : Igual s i j p) (v : i<j) (w : j<p) :
    ∀ k<p, s k=s (j-i+k) := by
  intro k b
  by_cases l : i≤k
  · have e := g (k-i) (by omega)
    rwa [show i+(k-i)=k by omega,show j+(k-i)=j-i+k by omega] at e
  have e := g (p-i+k) (by omega)
  rwa [show i+(p-i+k)=p+k by omega, show j+(p-i+k)=p+(j-i+k) by omega,
    ←a k b,←a (j-i+k) (by omega)] at e

theorem inverso (a : Doble s p) (l : d<p) (g : ∀ k<p, s k=s (d+k)) :
    ∀ k<p, s k=s (p-d+k) := by
  intro k b
  by_cases t : k<d
  · have e := g (p-d+k) (by omega)
    rw [show d+(p-d+k)=p+k by omega,←a k b] at e
    exact e.symm
  have e := g (k-d) (by omega)
  rw [show d+(k-d)=k by omega] at e
  rw [show p-d+k=p+(k-d) by omega, ←a (k-d) (by omega),e]

theorem anterior (a : Doble s p) (c : Primitiva s p) (v : i<j) (w : j<p) :
    ¬Igual s i j p := by
  intro g
  have r := giro a g v w
  by_cases y : 2*(j-i)≤p
  · exact c.2 (j-i) (by omega) y r
  exact c.2 (p-(j-i)) (by omega) (by omega) (inverso a (by omega) r)

theorem primera (a : Doble (bits x) p) (c : Primitiva (bits x) p) :
    Primera x p 0 p := by
  refine ⟨c.1,le_rfl,paridad.mp ?_,fun r t v w g=>anterior a c v w (paridad.mpr g)⟩
  intro i h
  rw [zero_add]
  exact a i h

theorem amplia (a : Doble s p) (c : Primitiva s p) (r : s 0≠s (2*p)) :
    Primitiva s (2*p+1) := by
  refine ⟨by omega,?_⟩
  intro d b h e
  rcases lt_or_eq_of_le (show d≤p by omega) with t|t
  · apply anterior a c b t
    intro k g
    rw [zero_add]
    exact e k (by omega)
  subst d
  have y := e 0 (by omega)
  have z := e p (by omega)
  rw [add_zero] at y
  rw [two_mul] at r
  exact r (y.trans z)

end CodexBUnaCopiaYUnBit
#print axioms CodexBUnaCopiaYUnBit.giro
#print axioms CodexBUnaCopiaYUnBit.inverso
#print axioms CodexBUnaCopiaYUnBit.anterior
#print axioms CodexBUnaCopiaYUnBit.primera
#print axioms CodexBUnaCopiaYUnBit.amplia
