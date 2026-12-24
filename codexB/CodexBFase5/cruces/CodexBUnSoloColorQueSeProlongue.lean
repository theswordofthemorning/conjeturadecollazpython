import CodexBTodasLasClasesEnCadaLinea

/- Codex B · R503. Si en una sola progresión basta un tramo fijo del mismo color para perpetuarlo a partir de algún índice, la conjetura se sigue. El color puede ser el de cualquier entero positivo. -/
namespace CodexBUnSoloColorQueSeProlongue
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2350000


theorem todos (f : Collatz) (u : 0<x) (v : 0<y) : Identicos x y :=
  identicos_trans ((llega_a_1_iff x).mp (f x u))
    (identicos_symm ((llega_a_1_iff y).mp (f y v)))

theorem unidos (p : 0<m) (v : Desde (color a m x)) :
    ∀ y, 0<y → Identicos x y := by
  obtain ⟨N,w⟩ := v
  intro y l
  obtain ⟨j,g,c⟩ := cualquiera l p a N
  exact identicos_trans (w j g.le) (identicos_symm c)

theorem basta (p : 0<m) (v : Desde (color a m x)) : Collatz := by
  intro y t
  have g := unidos p v
  exact (llega_a_1_iff y).mpr (identicos_trans (identicos_symm (g y t)) (g 1 (by decide)))

theorem extiende (l : 0<x) (p : 0<m) (f : Prolonga (color a m x) r H) :
    Collatz := by
  obtain ⟨i,w,_,v⟩ := tramo l p (by decide : 0<1) a 0 H r
  exact basta p ⟨i,sigue f w.le v⟩

theorem induccion (l : 0<x) (p : 0<m) (g : 0<a) : Collatz ↔ Induccion (color a m x) := by
  refine ⟨fun f=>⟨0,1,fun i _ _=>todos f l (positiva g m (i+1))⟩,?_⟩
  rintro ⟨r,H,w⟩
  exact extiende l p w

theorem incompatible (l : 0<x) (p : 0<m) (f : ¬Collatz) (a r H : ℕ) :
    ∃ i≥r, Tramo (color a m x) i H ∧ ¬color a m x (i+H) := by
  have t : ¬Prolonga (color a m x) r H := fun w=>f (extiende l p w)
  unfold Prolonga at t
  push Not at t
  exact t

theorem despues (l : 0<x) (p : 0<m) (f : ¬Collatz) (a r H : ℕ) (q : 0<M) :
    ∃ i≥r, ∃ j>i, i≡j [MOD M] ∧ Tramo (color a m x) i H ∧
      Tramo (color a m x) j (H+1) ∧ ¬color a m x (i+H) := by
  obtain ⟨i,w,t,e⟩ := incompatible l p f a r H
  obtain ⟨j,z,b,v⟩ := tramo l p q a i (H+1) i
  exact ⟨i,w,j,z,b,t,v,e⟩

theorem memoria (l : 0<x) (p : 0<m) (g : 0<a) : Collatz ↔ Memoria (color a m x) := by
  constructor
  · intro f
    exact ⟨0,1,1,by decide,fun i _ j _ _ _=>
      iff_of_true (todos f l (positiva g m (i+1))) (todos f l (positiva g m (j+1)))⟩
  rintro ⟨r,H,M,q,c⟩
  by_contra f
  obtain ⟨i,w,j,z,b,t,v,e⟩ := despues l p f a r H q
  exact e ((c i w j (by omega) b (fun d s=>iff_of_true (t d s) (v d (by omega)))).mpr
    (v H (by omega)))

end CodexBUnSoloColorQueSeProlongue
#print axioms CodexBUnSoloColorQueSeProlongue.todos
#print axioms CodexBUnSoloColorQueSeProlongue.unidos
#print axioms CodexBUnSoloColorQueSeProlongue.basta
#print axioms CodexBUnSoloColorQueSeProlongue.extiende
#print axioms CodexBUnSoloColorQueSeProlongue.induccion
#print axioms CodexBUnSoloColorQueSeProlongue.incompatible
#print axioms CodexBUnSoloColorQueSeProlongue.despues
#print axioms CodexBUnSoloColorQueSeProlongue.memoria
