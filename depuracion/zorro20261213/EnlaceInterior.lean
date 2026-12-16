/- La longitud fija el peso una vez especificados los lados.
   No se necesita que sea la primera visita. -/
import PisoEnlace
import FranjaEnlace
namespace EnlaceInterior
open Salidas TresUnos FranjaEnlace

theorem rigido {k m a b e f j N : Nat} (x : Lado k a e) (y : Lado m b f)
    (n : 1048576≤N) (l : N≤m) (s : m<k) (g : k<2*N) (h : iterar j a=b) (u : j≤400) :
    ∃ r, peso j a+e=r+f ∧ 2^j<2*3^r ∧ 3^r<2^j := by
  apply peso_fijo x y l s g h u
  apply PisoEnlace.piso
  · rw [h]; unfold Lado at y; omega
  rw [h]; unfold Lado at y; omega

theorem unico {r s j : Nat} (a : 2^j<2*3^r) (b : 3^r<2^j)
    (c : 2^j<2*3^s) (d : 3^s<2^j) : r=s := by
  rcases Nat.lt_trichotomy r s with t|t|t
  · have w := Nat.pow_le_pow_right (show 0<3 by decide) (show r+1≤s by omega)
    rw [Nat.pow_succ'] at w
    omega
  · exact t
  have w := Nat.pow_le_pow_right (show 0<3 by decide) (show s+1≤r by omega)
  rw [Nat.pow_succ'] at w
  omega

#print axioms rigido
#print axioms unico
end EnlaceInterior
