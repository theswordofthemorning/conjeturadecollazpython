import CodexBAvocetasLaParteBaja

/- Codex B · R734 · Avocetas. Cualquier aparición, incluso en el índice cero, activa su casilla. La tabla da testigos positivos en todas las fechas suficientemente altas de esa fase. -/
namespace CodexBAvocetasLaFechaDeUnaExcepcion
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasCuatroPorImpar (positivo cabe)
open CodexBAvocetasSeisFechasSinImpares (necesaria instala)
open CodexBAvocetasDelBitAlTramo (Acierto bit equiv tres)
open CodexBAvocetasUnBloqueDecide (pesoMinimo escaso)
open CodexBAvocetasLaParteBaja
open CodexBAvocetasDecisionDeUnDesfase (decide_uno)
open CodexBAvocetasCicloDelDesfase (finita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def casilla (g M p q j : ℕ) := bit g M p q || previa g M p q j
def limite (g M : ℕ) := 4*(pesoMinimo g M+3^(g+5))+15
def Hay (g M p q j : ℕ) := ∃ i, 0 < i ∧ i<2^(j+g) ∧ Acierto g M p q j i

variable {g M p q w y j i : ℕ}

theorem activa (a : Acierto g M p q j i) : casilla g M p q j=true := by
  rw [casilla,Bool.or_eq_true]
  cases h : bit g M p q with
  | true => exact Or.inl rfl
  | false =>
    right
    apply (todos ..).mpr
    refine ⟨_,escaso h a,_,(equiv ..).mp a,?_⟩
    rcases Nat.eq_zero_or_pos (peso j (V i)) with f|f
    · exact Or.inr (necesaria (i:=i) ⟨rfl,f⟩)
    exact Or.inl f

theorem coloca (t : Permitido g M p q j w) (l : 4*w+15≤j) :
    Hay g M p q j := by
  obtain ⟨y,h,u⟩ := t
  have b : ∃ i, 0 < i ∧ Trazo j w (V i) y := by
    rcases Nat.eq_zero_or_pos w with rfl|p
    · exact instala (u.resolve_left (by omega)) (by omega)
    exact positivo h.unidad p l
  obtain ⟨i,a,c⟩ := b
  refine ⟨i,a,cabe c ((Nat.le_add_right ..).trans_lt h.derecha),?_⟩
  rw [equiv,c.1,c.2]
  exact h

theorem bajos (l : 4*pesoMinimo g M+15≤j) (b : previa g M p q j=true) :
    Hay g M p q j := by
  obtain ⟨w,t,e⟩ := (todos ..).mp b
  exact coloca e (by omega)

theorem altos (l : limite g M≤j) (b : bit g M p q=true) : Hay g M p q j := by
  have a : 0<g+5 := by omega
  obtain ⟨w,t,e,y,h⟩ := (finita a (tres g) M p q).mp ((decide_uno a (tres g) M p q).mp b)
  unfold limite pesoMinimo at l
  refine coloca (w:=w) ⟨y,h,Or.inl ?_⟩ (by omega)
  unfold CodexBAvocetasRestosDeUnaRecta.comienzo at t
  omega

theorem exacta (l : limite g M≤j) : casilla g M p q j=true ↔ Hay g M p q j := by
  rw [casilla,Bool.or_eq_true]
  constructor
  · rintro (e|e)
    · exact altos l e
    exact bajos (by
      unfold limite at l
      have z : 0<3^(g+5) := by positivity
      omega) e
  rintro ⟨i,_,_,a⟩
  exact Bool.or_eq_true _ _ |>.mp (activa a)

end CodexBAvocetasLaFechaDeUnaExcepcion
#print axioms CodexBAvocetasLaFechaDeUnaExcepcion.activa
#print axioms CodexBAvocetasLaFechaDeUnaExcepcion.coloca
#print axioms CodexBAvocetasLaFechaDeUnaExcepcion.bajos
#print axioms CodexBAvocetasLaFechaDeUnaExcepcion.altos
#print axioms CodexBAvocetasLaFechaDeUnaExcepcion.exacta
