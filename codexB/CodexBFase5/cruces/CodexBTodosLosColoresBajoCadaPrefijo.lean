import CodexBUnaFranjaParaTodosLosPrefijos

/- Codex B · R509. Todo prefijo binario positivo admite tramos de la longitud deseada dentro de cualquier clase. Funciona a todas las profundidades grandes, con peso y destino fijos. -/
namespace CodexBTodosLosColoresBajoCadaPrefijo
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
open CodexBUnaFranjaParaTodosLosPrefijos (Ventana Franja franjas)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2350000


theorem ajuste (p : 0<m) (u : x%3≠0) (K W : ℕ) :
    ∃ k≥K, ∃ w≥W, ∃ y, y%3≠0 ∧ y<3^w ∧ 3^w*m+y=2^k*x := by
  obtain ⟨k,l,w,g,e⟩ := cociente p (by omega : 0<x) K (W+1)
  have v : 3∣3^w := by
    rcases w with _|w
    · omega
    rw [pow_succ]
    exact Nat.dvd_mul_left _ _
  refine ⟨k,l,w,by omega,(2^k*x)%3^w,?_,Nat.mod_lt _ (by positivity),?_⟩
  · rw [Nat.mod_mod_of_dvd _ v]
    exact CodexBPasoTernario.unidad x u k
  have r := Nat.div_add_mod (2^k*x) (3^w)
  rwa [e] at r

theorem coloca (p : 0<m) (u : x%3≠0) (L K N : ℕ) :
    ∃ k≥K, ∃ w≥N, ∃ H, ∀ d≥H, ∃ t, 0<t ∧ t+L<2^d ∧
      ∀ i≤L, Trazo d w (2^d*m+(t+i)) (2^k*x) := by
  obtain ⟨W,f⟩ := franjas L
  obtain ⟨k,l,w,e,y,v,a,r⟩ := ajuste p u K (max W N)
  obtain ⟨H,g⟩ := f w (by omega)
  refine ⟨k,l,w,by omega,H,fun d b=>?_⟩
  obtain ⟨t,h,j,c⟩ := g d b y v a
  exact ⟨t,h,j,fun i z=>r ▸ c i z m⟩

theorem clase (p : 0<m) (g : 0<x) (L : ℕ) :
    ∃ H, ∀ d≥H, ∃ z, Ventana m d z ∧ Ventana m d (z+L) ∧ ∀ i≤L, Identicos x (z+i) := by
  obtain ⟨j,u⟩ := CodexBUmbralDeVentanas.unidad x g
  obtain ⟨k,_,w,_,H,f⟩ := coloca p u L 0 0
  refine ⟨H,fun d b=>?_⟩
  obtain ⟨t,h,l,e⟩ := f d b
  have r : 2^d*(m+1)=2^d*m+2^d := Nat.mul_succ _ _
  refine ⟨2^d*m+t,by unfold Ventana;omega,by unfold Ventana;omega,fun i z=>?_⟩
  exact (CodexBIdentidad.shortcut ..).mpr ⟨j,d+k,by rw [add_assoc,sumar d k,(e i z).1,quita]⟩

end CodexBTodosLosColoresBajoCadaPrefijo
#print axioms CodexBTodosLosColoresBajoCadaPrefijo.ajuste
#print axioms CodexBTodosLosColoresBajoCadaPrefijo.coloca
#print axioms CodexBTodosLosColoresBajoCadaPrefijo.clase
