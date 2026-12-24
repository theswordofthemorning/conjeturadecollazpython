import CodexBNingunPrefijoDecideLaClase

/- Codex B · R513. Una diferencia de color bajo un prefijo obliga a una arista de cambio en su cubo binario. El par obtenido sólo difiere en un bit. -/
namespace CodexBUnSoloBitIntermedio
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2350000


variable {P : ℕ → Prop}

def Cambio (P : ℕ → Prop) (r d : ℕ) := ∃ i k, k<d ∧ Ventana r d i ∧
  Ventana r d (i+2^k) ∧ i%2^(k+1)<2^k ∧ ¬(P i ↔ P (i+2^k))

theorem incluye (r d n : ℕ) : Ventana r (d+1) n ↔
    Ventana (2*r) d n ∨ Ventana (2*r+1) d n := by
  unfold Ventana
  rw [pow_succ]
  ring_nf
  omega

theorem izquierda (r d : ℕ) : Ventana (2*r) d (2^(d+1)*r) := by
  unfold Ventana
  have t : 0<2^d := by positivity
  rw [pow_succ]
  ring_nf
  omega

theorem derecha (r d : ℕ) : Ventana (2*r+1) d (2^(d+1)*r+2^d) := by
  unfold Ventana
  have t : 0<2^d := by positivity
  rw [pow_succ]
  ring_nf
  omega

theorem uniforme (h : ¬Cambio P r d) : Uniforme P r d := by
  induction d generalizing r with
  | zero =>
    intro i j u v
    unfold Ventana at u v
    simp only [pow_zero,one_mul] at u v
    rw [show i=j by omega]
  | succ d ih =>
    have f : Uniforme P (2*r) d := by
      apply ih
      rintro ⟨i,k,l,u,v,z,w⟩
      exact h ⟨i,k,by omega,(incluye ..).mpr (Or.inl u),(incluye ..).mpr (Or.inl v),z,w⟩
    have g : Uniforme P (2*r+1) d := by
      apply ih
      rintro ⟨i,k,l,u,v,z,w⟩
      exact h ⟨i,k,by omega,(incluye ..).mpr (Or.inr u),(incluye ..).mpr (Or.inr v),z,w⟩
    have e : P (2^(d+1)*r) ↔ P (2^(d+1)*r+2^d) := by
      by_contra v
      exact h ⟨_,d,by omega,(incluye ..).mpr (Or.inl (izquierda r d)),
        (incluye ..).mpr (Or.inr (derecha r d)),by rw [Nat.mul_mod_right];positivity,v⟩
    have c (i : ℕ) (u : Ventana r (d+1) i) : P i ↔ P (2^(d+1)*r) := by
      rcases (incluye ..).mp u with s|s
      · exact f _ _ s (izquierda r d)
      exact (g _ _ s (derecha r d)).trans e.symm
    exact fun i j u v=>(c i u).trans (c j v).symm

theorem arista (h : Mezcla P r d) : Cambio P r d := by
  by_contra v
  exact choca h (uniforme v)

theorem cada_nivel (f : ¬Collatz) (l : 0<x) (p : 0<m) (g : 0<r) (a : ℕ) :
    ∃ H, ∀ d≥H, Cambio (color a m x) r d := by
  obtain ⟨H,e⟩ := mezcla f l p g a
  exact ⟨H,fun d v=>arista (e d v)⟩

end CodexBUnSoloBitIntermedio
#print axioms CodexBUnSoloBitIntermedio.incluye
#print axioms CodexBUnSoloBitIntermedio.izquierda
#print axioms CodexBUnSoloBitIntermedio.derecha
#print axioms CodexBUnSoloBitIntermedio.uniforme
#print axioms CodexBUnSoloBitIntermedio.arista
#print axioms CodexBUnSoloBitIntermedio.cada_nivel
