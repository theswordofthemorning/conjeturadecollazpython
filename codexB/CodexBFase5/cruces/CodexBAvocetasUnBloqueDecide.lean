import CodexBAvocetasDelBitAlTramo

/- Codex B · R729 · Avocetas. Un bloque finito de tamaño prescrito obliga a repetir bloques tan largos como se quiera. Si la tabla falla, todas las apariciones tienen peso anterior acotado. -/
namespace CodexBAvocetasUnBloqueDecide
open Reinicios (peso)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasRestosDeUnaRecta (comienzo)
open CodexBAvocetasDecisionDeUnDesfase (decide_uno)
open CodexBAvocetasUnaColumnaDePesoAlto (pesa)
open CodexBAvocetasDelBitAlTramo
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def pesoMinimo (g M : ℕ) := comienzo (g+5) M
def Aparece (g M p q : ℕ) :=
  ∃ j≥pesoMinimo g M+1, Racha g M p q j (2^pesoMinimo g M-1)

variable {g M p q i j : ℕ}

theorem uno (a : Acierto g M p q j i) (l : pesoMinimo g M≤peso j (V i)) :
    bit g M p q=true :=
  (decide_uno (by omega : 0<g+5) (tres g) M p q).mpr ⟨_,l,_,(equiv ..).mp a⟩

theorem obliga (h : Aparece g M p q) : bit g M p q=true := by
  obtain ⟨j,t,i,_,_,f⟩ := h
  obtain ⟨a,l,r⟩ := pesa t i
  exact uno (f a (by omega)) r

theorem existe (h : Plenas g M p q) : Aparece g M p q := by
  obtain ⟨H,t⟩ := h (2^pesoMinimo g M-1)
  exact ⟨max H (pesoMinimo g M+1),le_max_right ..,t _ (le_max_left ..)⟩

theorem finito (g M p q : ℕ) : bit g M p q=true ↔ Plenas g M p q :=
  ⟨suficientes,fun t=>obliga (existe t)⟩

theorem umbral (g M p q : ℕ) : Aparece g M p q ↔ Plenas g M p q :=
  ⟨fun t=>suficientes (obliga t),existe⟩

theorem escaso (t : bit g M p q=false) (a : Acierto g M p q j i) :
    peso j (V i)<pesoMinimo g M := by
  by_contra! f
  exact Bool.noConfusion (t.symm.trans (uno a f))

end CodexBAvocetasUnBloqueDecide
#print axioms CodexBAvocetasUnBloqueDecide.uno
#print axioms CodexBAvocetasUnBloqueDecide.obliga
#print axioms CodexBAvocetasUnBloqueDecide.existe
#print axioms CodexBAvocetasUnBloqueDecide.finito
#print axioms CodexBAvocetasUnBloqueDecide.umbral
#print axioms CodexBAvocetasUnBloqueDecide.escaso
