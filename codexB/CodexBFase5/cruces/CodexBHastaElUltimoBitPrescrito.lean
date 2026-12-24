import CodexBUnSoloBitIntermedio

/- Codex B · R514. La arista de cambio aparece incluso después de elegir el prefijo y el sufijo exacto. El bit intermedio puede variar con el nivel. -/
namespace CodexBHastaElUltimoBitPrescrito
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
open CodexBLosPrefijosDeUnaProgresion (prefijo)
open CodexBLosDosExtremosDeLaDireccion (intermedia ambos coinciden)
open CodexBNingunPrefijoDecideLaClase (Mezcla Uniforme choca distinta mezcla)
open CodexBUnSoloBitIntermedio (Cambio cada_nivel)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2350000


def Filo (P : ℕ → Prop) (r d b s : ℕ) := ∃ n k,
  b≤k ∧ k<d ∧ Ventana r d n ∧ Ventana r d (n+2^k) ∧
  n%2^b=s ∧ (n+2^k)%2^b=s ∧ n%2^(k+1)<2^k ∧ ¬(P n ↔ P (n+2^k))

theorem amplifica (p : Ventana r d i) (l : s<2^b) : Ventana r (b+d) (s+2^b*i) := by
  have u := Nat.mul_le_mul_left (2^b) p.1
  have v := Nat.mul_le_mul_left (2^b) (show i+1≤2^d*(r+1) from p.2)
  unfold Ventana
  rw [pow_add,mul_assoc,mul_assoc (2^b) (2^d)]
  rw [Nat.mul_succ] at v
  omega

theorem bit (h : i%2^(k+1)<2^k) (l : s<2^b) :
    (s+2^b*i)%2^(b+k+1)<2^(b+k) := by
  have t := Nat.mul_le_mul_left (2^b) (show i%2^(k+1)+1≤2^k from h)
  rw [Nat.mul_succ] at t
  have g : s+2^b*(i%2^(k+1))<2^(b+k) := by rw [pow_add 2 b k];omega
  have v : s+2^b*i=s+2^b*(i%2^(k+1))+2^(b+k+1)*(i/2^(k+1)) := by
    rw [Nat.add_assoc b k 1,pow_add 2 b (k+1),mul_assoc,add_assoc,←mul_add,Nat.mod_add_div]
  rw [v,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt
    (g.trans (Nat.pow_lt_pow_right (by decide : 1<2) (by omega)))]
  exact g

theorem sufijo (l : s<2^b) (i : ℕ) : (s+2^b*i)%2^b=s := by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]

theorem entra (a m x b s i : ℕ) :
    color (a+m*s) (m*2^b) x i ↔ color a m x (s+2^b*i) := by
  unfold color linea
  rw [mul_add,←mul_assoc,←add_assoc]

theorem eleva (h : Cambio (color (a+m*s) (m*2^b) x) r d) (l : s<2^b) :
    Filo (color a m x) r (b+d) b s := by
  obtain ⟨i,k,v,f,g,t,e⟩ := h
  have w : s+2^b*i+2^(b+k)=s+2^b*(i+2^k) := by rw [pow_add,mul_add,add_assoc]
  refine ⟨s+2^b*i,b+k,by omega,by omega,amplifica f l,by rw [w];exact amplifica g l,
    sufijo l _,by rw [w];exact sufijo l _,bit t l,?_⟩
  rw [w,←entra,←entra]
  exact e

theorem arista (f : ¬Collatz) (u : 0<x) (p : 0<m) (g : 0<r) (a b : ℕ) (l : s<2^b) :
    ∃ H, ∀ d≥H, Filo (color a m x) r d b s := by
  obtain ⟨H,e⟩ := cada_nivel f u (Nat.mul_pos p (show 0<2^b by positivity)) g (a+m*s)
  refine ⟨b+H,fun d t=>?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : b≤d)
  exact eleva (e j (by omega)) l

end CodexBHastaElUltimoBitPrescrito
#print axioms CodexBHastaElUltimoBitPrescrito.amplifica
#print axioms CodexBHastaElUltimoBitPrescrito.bit
#print axioms CodexBHastaElUltimoBitPrescrito.sufijo
#print axioms CodexBHastaElUltimoBitPrescrito.entra
#print axioms CodexBHastaElUltimoBitPrescrito.eleva
#print axioms CodexBHastaElUltimoBitPrescrito.arista
