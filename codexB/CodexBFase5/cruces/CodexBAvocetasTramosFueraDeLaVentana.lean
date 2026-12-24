import CodexBAvocetasUnaColisionQueSeLevanta

/- Codex B · R716 · Avocetas. Toda semilla compatible ocupa bloques arbitrariamente largos en cada profundidad suficiente, con la misma reunión y sin ninguna cita local. -/
namespace CodexBAvocetasTramosFueraDeLaVentana
open Salidas (iterar sumar)
open CodexBAvocetasFilaDeUves (N V)
open CodexBAvocetasDosBordes (Ventana)
open CodexBAvocetasInstalarUnDestino (ancho instala)
open CodexBAvocetasLejosDeAmbosBordes (rama interior)
open CodexBAvocetasUnaColisionQueSeLevanta (Paso Patron alto)
open CodexBAvocetasColumnasVisibles (dos)
open CodexBTrazo (Trazo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def Fuera (d i g p q : ℕ) :=
  iterar (d+5) (N d i p)=iterar (d-g) (N d i q) ∧ ∀ k, ¬Ventana d i k

def Bloque (d L g p q : ℕ) :=
  ∃ i, 0 < i ∧ i+L<2^d ∧ ∀ a≤L, Fuera d (i+a) g p q

variable {i j g p q w y e m b : ℕ}

theorem puntual (h : Patron g p q w y) (t : Trazo j w (V i) y) (l : i<2^(j+g)) :
    Fuera (j+g) i g p q := by
  constructor
  · rw [add_assoc,sumar,rama t,Nat.add_sub_cancel,rama t]
    exact h.cita
  exact fun k f=>interior t l h.izquierda h.derecha ((dos l).mpr ⟨k,f⟩)

theorem bloques (h : Paso g p q w y e m b) (L : ℕ) :
    ∃ H, ∀ d≥H, Bloque d L g p q := by
  obtain ⟨W,f⟩ := instala L
  obtain ⟨v,u,z,r⟩ := alto h W
  obtain ⟨D,t⟩ := f v u
  refine ⟨D+g,fun d a=>?_⟩
  obtain ⟨j,l⟩ := Nat.exists_eq_add_of_le (show g≤d by omega)
  obtain ⟨i,s,c,filas⟩ := t j (by omega) g z r.unidad
    ((Nat.le_add_right ..).trans_lt r.derecha)
  rw [show d=j+g by omega]
  exact ⟨i,s,c,fun x v=>puntual r (filas x v) (by omega)⟩

end CodexBAvocetasTramosFueraDeLaVentana
#print axioms CodexBAvocetasTramosFueraDeLaVentana.puntual
#print axioms CodexBAvocetasTramosFueraDeLaVentana.bloques
