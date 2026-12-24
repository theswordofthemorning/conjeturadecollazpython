import CodexBAvocetasRedondeoPorFuera

/- Codex B · R820 · Avocetas. La suma de cuatro términos enteros del determinante es pequeña respecto del producto de las sumas de pendientes. -/
namespace CodexBAvocetasElDeterminantePequeno
open CodexBAvocetasLasDosPendientes (Cerca)
variable {F C A L B V x p q r s : ℤ}

def det (A L B V p q r s : ℤ) :=
  (p-r)*A*B+(s-p)*A*V+(r-q)*L*B+(q-s)*L*V

theorem intercambio {f h x y : ℤ} (u : 0≤f) (v : 0≤h) (g : f*|x|≤y)
    {a : ℤ} (t : |a|≤h) : f*|a*x|≤h*y := by
  rw [abs_mul,mul_left_comm]
  exact (mul_le_mul_of_nonneg_right t (mul_nonneg u (abs_nonneg _))).trans
    (mul_le_mul_of_nonneg_left g v)

theorem diferencia (a : 0≤A) (b : 0≤B) : |A-B|≤A+B := by rw [abs_le];omega

theorem cota (f : 0≤F) (c : 0<C) (a : 0≤A) (l : 0≤L) (b : 0≤B) (v : 0≤V)
    (e : Cerca F C A L (x+C*p) (x+C*q))
    (u : Cerca F C B V (x+C*r) (x+C*s)) :
    F*|det A L B V p q r s|≤32*(A+L)*(B+V) := by
  have z : C*det A L B V p q r s=
      (B-V)*(A*(x+C*p)-L*(x+C*q))-(A-L)*(B*(x+C*r)-V*(x+C*s)) := by
    unfold det
    ring
  apply le_of_mul_le_mul_left _ c
  rw [mul_left_comm C F,←abs_of_pos c,←abs_mul,z,abs_of_pos c]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) f)
  rw [mul_add]
  have h := add_le_add (intercambio f (add_nonneg b v) e (diferencia b v))
    (intercambio f (add_nonneg a l) u (diferencia a l))
  exact h.trans_eq (by ring)

end CodexBAvocetasElDeterminantePequeno
#print axioms CodexBAvocetasElDeterminantePequeno.intercambio
#print axioms CodexBAvocetasElDeterminantePequeno.diferencia
#print axioms CodexBAvocetasElDeterminantePequeno.cota
