import CodexBCualquierCocienteEntero

/- Codex B · R508. En todas las columnas binarias a la vez hay tramos de sufijos comunes que leen una progresión ternaria exacta. La longitud del sufijo crece y el peso queda fijo. -/
namespace CodexBUnaFranjaParaTodosLosPrefijos
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBEncuentroDieciseis (viajero grande)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm LlegaA1 llega_a_1_iff Collatz)
open CodexBLaFilaDeLosDieciocho (pico Acierta Desde)
open CodexBHayTramosLimpiosDeCualquierLargo (Tramo)
open CodexBFilasEnteras (cada)
open CodexBHojaFija (claseDe)
open CodexBSincronia (Coinciden)
open CodexBTodasLasClasesEnCadaLinea (linea color bloque tramo cualquiera positiva)
open CodexBUnSoloColorQueSeProlongue (todos extiende incompatible despues)
open CodexBElPuenteEntreTresUves (vertice visible)
open CodexBTrazo (Trazo)
open CodexBTamanoSocio (limites)
open CodexBDosPotenciasCasiIguales (cerca)
open CodexBElPrimerCruceDeLaEscala (cruza)
open CodexBCualquierCocienteEntero (cociente)
open CodexBCopiasEnProgresion (quita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2350000


def Ventana (m d x : ℕ) := 2^d*m≤x ∧ x<2^d*(m+1)

def Franja (d w y L t : ℕ) := 0<t ∧ t+L<2^d ∧
  ∀ i≤L, ∀ m, Trazo d w (2^d*m+(t+i)) (3^w*m+y)

theorem cabe (h : Trazo d w x y) (u : y<3^w) : x<2^d := by
  have v := (limites h).1.trans_lt (Nat.mul_lt_mul_of_pos_left u (show 0<2^d by positivity))
  rw [mul_comm (2^d) (3^w)] at v
  exact Nat.lt_of_mul_lt_mul_left v

theorem levanta (h : Trazo d w x y) (m : ℕ) :
    Trazo d w (2^d*m+x) (3^w*m+y) := by
  have q := alzar d x m
  rw [h.1,h.2] at q
  rw [add_comm (2^d*m),add_comm (3^w*m)]
  exact q

theorem franjas (L : ℕ) : ∃ W, ∀ w≥W, ∃ H, ∀ d≥H,
    ∀ y, y%3≠0 → y<3^w → ∃ t, Franja d w y L t := by
  obtain ⟨W,f⟩ := CodexBFilasEnteras.todas (by decide : 0<1) L
  refine ⟨W,fun w g=>?_⟩
  obtain ⟨H,t⟩ := f w g
  refine ⟨H,fun d e y u l=>?_⟩
  have v : 0<y := by omega
  obtain ⟨n,p,a⟩ := t d e y u 0 (by rw [mul_zero];positivity)
  have b (i : ℕ) (r : i≤L) : Trazo d w (n+i) y := by
    simpa only [one_mul,zero_add] using a i r 0 (by decide)
  exact ⟨n,p,cabe (b L le_rfl) l,fun i r m=>levanta (b i r) m⟩

theorem dentro (e : Franja d w y L t) (m : ℕ) (u : i≤L) :
    Ventana m d (2^d*m+(t+i)) := by
  have g := e.2.1
  unfold Ventana
  rw [Nat.mul_succ]
  omega

theorem lee (e : Franja d w y L t) (m : ℕ) (u : i≤L) :
    Identicos (2^d*m+(t+i)) (3^w*m+y) := by
  exact (CodexBIdentidad.shortcut ..).mpr ⟨d,0,by rw [(e.2.2 i u m).1,iterar]⟩

end CodexBUnaFranjaParaTodosLosPrefijos
#print axioms CodexBUnaFranjaParaTodosLosPrefijos.cabe
#print axioms CodexBUnaFranjaParaTodosLosPrefijos.levanta
#print axioms CodexBUnaFranjaParaTodosLosPrefijos.franjas
#print axioms CodexBUnaFranjaParaTodosLosPrefijos.dentro
#print axioms CodexBUnaFranjaParaTodosLosPrefijos.lee
