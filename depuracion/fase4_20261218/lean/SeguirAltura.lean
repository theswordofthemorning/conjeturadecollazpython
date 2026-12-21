import CuatroSalidas

namespace CuatroPruebas
open Salidas Reinicios Letras PrecioLateral
variable {s z u j l w p n v : ℕ}

/-- Si sigue pendiente el signo en un sitio de resto 2, la salida
al final de la racha actual tiene que ser 01. Incluye s=0. -/
theorem conflicto (hz : z%3=2) (hr : z+1=2^s*u) (hu : u%2=1)
    (hs : ∀ a, Elige z a → a=1) : iterar s z%4=2 := by
  induction s generalizing z u with
  | zero =>
    rw [pow_zero,one_mul] at hr
    have e : (T z)%3=1 := by unfold T; split <;> omega
    have h := hs _ (.sigue z _ hz (.decide _ e))
    rw [show T z=z/2 by rw [T,ite_eq_left (by omega : z%2=0)]] at h
    change z%4=2
    omega
  | succ s ih =>
    rw [pow_succ',mul_assoc] at hr
    have e : T z = (3*z+1)/2 := by rw [T,ite_eq_right (by omega)]
    apply ih (u:=3*u)
    · omega
    · rw [mul_left_comm]; omega
    · omega
    · exact fun a ha => hs _ (.sigue z a hz ha)

def piso (j : ℕ) : ℕ := 4961*j/7863

theorem margen (h : piso j + 14 ≤ w) (hv : 4961*n ≤ 7863*v) :
    piso (j+n) + 14 ≤ w+v := by
  unfold piso at *
  omega

/-- Sin avisos en curso. Los cuatro cortes y el signo dejan libres
ambos bits si la altura supera el piso en al menos 13. -/
theorem inactivos (h : piso j + 13 ≤ w) (hp : p ≤ 11) (l : ℕ) :
    p + piso (j-l) < w ∧ p + piso (j-l) < w+1 ∧
    p + piso (j+1-l) < w ∧ piso j+1 < w ∧ piso (j+1) < w := by
  unfold piso at *
  omega

end CuatroPruebas

#print axioms CuatroPruebas.conflicto
#print axioms CuatroPruebas.margen
#print axioms CuatroPruebas.inactivos
