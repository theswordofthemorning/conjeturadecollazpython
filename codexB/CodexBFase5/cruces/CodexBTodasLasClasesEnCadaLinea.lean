import CodexBUnaUveAcotadaPorCadaNumero
import CodexBFilasEnteras

/- Codex B · R502. En cualquier progresión de paso positivo, cada clase ocupa tramos arbitrarios desde cualquier fase modular y tan tarde como se pida. Se conserva incluso la coincidencia a igualdad de reloj. -/
namespace CodexBTodasLasClasesEnCadaLinea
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
open CodexBFilasEnteras (cada)
open CodexBHojaFija (claseDe)
open CodexBSincronia (Coinciden)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2350000


def linea (a m n : ℕ) := a+m*n

def color (a m x n : ℕ) := Identicos x (linea a m n)

theorem bloque (l : 0<x) (p : 0<m) (q : 0<M) (a r H N : ℕ) :
    ∃ j>N, r≡j [MOD M] ∧ ∀ i≤H, Coinciden x (linea a m (j+i)) := by
  let c := a+m*(r+H)+1
  let d := M*c
  have pc : 0<c := by unfold c;omega
  have pd : 0<d := Nat.mul_pos q pc
  have w : c≤m*d := (Nat.le_mul_of_pos_left _ q).trans (Nat.le_mul_of_pos_left _ p)
  obtain ⟨t,b,u⟩ := cada (Nat.mul_pos p pd) l H N
  refine ⟨r+d*t,by have := Nat.le_mul_of_pos_left t pd;omega,?_,?_⟩
  · show r%M=(r+M*c*t)%M
    rw [mul_assoc,Nat.add_mul_mod_self_left]
  intro i g
  have s := Nat.mul_le_mul_left m (Nat.add_le_add_left g r)
  have h : a+m*(r+i)<m*d := by unfold c at w;omega
  have v := u 0 (by omega) _ h
  rw [show linea a m (r+d*t+i)=a+m*(r+i)+m*d*(t+0) by unfold linea;ring]
  exact v

theorem tramo (l : 0<x) (p : 0<m) (q : 0<M) (a r H N : ℕ) :
    ∃ j>N, r≡j [MOD M] ∧ Tramo (color a m x) j H := by
  obtain ⟨j,v,b,u⟩ := bloque l p q a r H N
  exact ⟨j,v,b,fun i w=>claseDe (u i w.le)⟩

theorem cualquiera (l : 0<x) (p : 0<m) (a N : ℕ) :
    ∃ i>N, color a m x i := by
  obtain ⟨i,g,_,v⟩ := bloque l p (by decide : 0<1) a 0 0 N
  exact ⟨i,g,claseDe (v 0 le_rfl)⟩

theorem positiva (v : 0<a) (m i : ℕ) : 0<linea a m i := by unfold linea;omega

end CodexBTodasLasClasesEnCadaLinea
#print axioms CodexBTodasLasClasesEnCadaLinea.bloque
#print axioms CodexBTodasLasClasesEnCadaLinea.tramo
#print axioms CodexBTodasLasClasesEnCadaLinea.cualquiera
#print axioms CodexBTodasLasClasesEnCadaLinea.positiva
