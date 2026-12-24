import CodexBLosDosExtremosDeLaDireccion

/- Codex B · R512. Si Collatz falla, bajo cada prefijo hay tramos de signo contrario de cualquier longitud y con el mismo resto prescrito. Se repiten desde cierta profundidad en adelante. -/
namespace CodexBNingunPrefijoDecideLaClase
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2350000


variable {P : ℕ → Prop}

def Mezcla (P : ℕ → Prop) (r d : ℕ) := ∃ i j, Ventana r d i ∧ Ventana r d j ∧ P i ∧ ¬P j
def Uniforme (P : ℕ → Prop) (r d : ℕ) := ∀ i j, Ventana r d i → Ventana r d j → (P i ↔ P j)

theorem choca (g : Mezcla P r d) : ¬Uniforme P r d := by
  obtain ⟨i,j,t,u,p,e⟩ := g
  exact fun c=>e ((c i j t u).mp p)

theorem distinta (f : ¬Collatz) (x : ℕ) : ∃ y, 0<y ∧ ¬Identicos x y := by
  by_contra! h
  apply f
  intro y p
  exact (llega_a_1_iff y).mpr (identicos_trans (identicos_symm (h y p)) (h 1 (by decide)))

theorem dos (f : ¬Collatz) (l : 0<x) (p : 0<m) (g : 0<r) (q : 0<M) (a L : ℕ) :
    ∃ H, ∀ d≥H, ∀ s, ∃ i j, Ventana r d i ∧ Ventana r d j ∧
      i%M=s%M ∧ j%M=s%M ∧
      ∀ k≤L, color a m x (i+k) ∧ ¬color a m x (j+k) := by
  obtain ⟨y,t,b⟩ := distinta f x
  obtain ⟨H,e⟩ := coinciden l t p g q a L
  refine ⟨H,fun d v s=>?_⟩
  obtain ⟨i,j,u,w,c,z,h⟩ := e d v s
  exact ⟨i,j,u,w,c,z,fun k o=>⟨(h k o).1,
    fun r=>b (identicos_trans r (identicos_symm (h k o).2))⟩⟩

theorem mezcla (f : ¬Collatz) (l : 0<x) (p : 0<m) (g : 0<r) (a : ℕ) :
    ∃ H, ∀ d≥H, Mezcla (color a m x) r d := by
  obtain ⟨H,t⟩ := dos f l p g (by decide : 0<1) a 0
  refine ⟨H,fun d w=>?_⟩
  obtain ⟨i,j,b,c,_,_,e⟩ := t d w 0
  exact ⟨i,j,b,c,e 0 le_rfl⟩

theorem criterio (l : 0<x) (p : 0<m) (g : 0<r) (a : ℕ) :
    Collatz ↔ ∀ H, ∃ d≥H, Uniforme (color a m x) r d := by
  constructor
  · intro f H
    refine ⟨H,le_rfl,fun i j b c=>?_⟩
    have pos (n : ℕ) (t : Ventana r H n) : color a m x n := by
      have s := lt_of_lt_of_le (Nat.mul_pos (show 0<2^H by positivity) g) t.1
      apply todos f l
      unfold linea
      exact lt_of_lt_of_le (Nat.mul_pos p s) (Nat.le_add_left _ _)
    exact iff_of_true (pos i b) (pos j c)
  intro t
  by_contra f
  obtain ⟨H,e⟩ := mezcla f l p g a
  obtain ⟨d,b,w⟩ := t H
  exact choca (e d b) w

end CodexBNingunPrefijoDecideLaClase
#print axioms CodexBNingunPrefijoDecideLaClase.choca
#print axioms CodexBNingunPrefijoDecideLaClase.distinta
#print axioms CodexBNingunPrefijoDecideLaClase.dos
#print axioms CodexBNingunPrefijoDecideLaClase.mezcla
#print axioms CodexBNingunPrefijoDecideLaClase.criterio
