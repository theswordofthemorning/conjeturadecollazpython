import CodexBUnSoloColorQueSeProlongue

/- Codex B · R504. Bastaría una línea fija de posiciones de la fila y una regla de prolongación entre dos V verdaderas de la misma clase y su siguiente posición. -/
namespace CodexBElPuenteEntreTresUves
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
open CodexBTodasLasClasesEnCadaLinea (linea color bloque tramo cualquiera positiva)
open CodexBUnSoloColorQueSeProlongue (todos extiende incompatible despues)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2350000


def vertice (r d i : ℕ) := pico (r+d*i)

theorem formula (r d i : ℕ) : vertice r d i=linea (pico r) (18*d) i := by
  unfold vertice linea pico;ring

theorem pequeno (k : ℕ) : iterar k 1≤2 := by
  induction k with
  | zero => rw [iterar];decide
  | succ k ih =>
    rw [paso]
    unfold T
    split_ifs <;> omega

theorem vuelve (p : Periodico x) (f : Identicos 1 x) : x≤2 := by
  obtain ⟨d,l,t⟩ := p
  obtain ⟨i,j,e⟩ := (CodexBIdentidad.shortcut ..).mp f
  have h := CodexBElPrecioDeUnCicloDesconocido.mult t j
  obtain ⟨k,r⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right j l)
  rw [r,sumar,←e,←sumar] at h
  exact h ▸ pequeno (i+k)

theorem visible (p : viajero a) (b h : ℕ) (f : Identicos 1 (pico n)) : Acierta a b h n := by
  apply (exacto p).mpr
  intro t
  have := vuelve t f
  unfold pico at this
  omega

def Puente (a b h r d N : ℕ) :=
  ∀ i≥N, Acierta a b h (r+d*i) → Acierta a b h (r+d*(i+1)) →
    Identicos (vertice r d i) (vertice r d (i+1)) →
    Identicos (vertice r d (i+1)) (vertice r d (i+2))

theorem criterio (p : viajero a) (b h r : ℕ) (w : 0<d) (N : ℕ) :
    Collatz ↔ Puente a b h r d N := by
  constructor
  · intro f i _ _ _ _
    apply todos f <;> unfold vertice pico <;> omega
  intro v
  apply extiende (a:=pico r) (r:=N) (H:=2) (by decide : 0<1)
    (Nat.mul_pos (by decide : 0<18) w)
  intro i l t
  have x := t 0 (by decide)
  have y := t 1 (by decide)
  unfold color at x y ⊢
  rw [←formula,Nat.add_zero] at x
  rw [←formula] at y ⊢
  have z := identicos_trans (identicos_symm x) y
  exact identicos_trans y (v i l (visible p b h x) (visible p b h y) z)

end CodexBElPuenteEntreTresUves
#print axioms CodexBElPuenteEntreTresUves.formula
#print axioms CodexBElPuenteEntreTresUves.pequeno
#print axioms CodexBElPuenteEntreTresUves.vuelve
#print axioms CodexBElPuenteEntreTresUves.visible
#print axioms CodexBElPuenteEntreTresUves.criterio
