/- La tercera coincidencia no puede agotar otra vez el ancho disponible. -/
import BitsDobles
namespace Camaleonas.Doble
open Salidas CadenaDeCortes
variable {x y a b c B K : ℕ}

theorem Lectura.limite (h : Lectura a b c x y) (he : Estimacion 3 60000 K)
    (hx : x<2^B) (hy : y<2^B) :
    500*(a+b+c)≤1001*B+293*(a+b)+500*(K.log2+10) := by
  have ha := h.primero.longitud hx hy
  have hx' : salir a x<2^(B+extra (a+1)) := bits hx _
  have hy' : salir a y<2^(B+extra (a+1)) := bits hy _
  have hb := h.segundo.longitud hx' hy'
  by_cases hc : 2≤c
  · have ht := estimar he ha hb rfl (h.datos hx hy hx' hy' hc)
    unfold ancho extra at ht
    unfold extra at hb
    omega
  unfold extra at hb
  omega

theorem Lectura.tiempos {p : ℕ} (h : Lectura a b c (iterar (p+1) x) (iterar (p+1) y))
    (he : Estimacion 3 60000 K) (hx : x<2^B) (hy : y<2^B) :
    500*(p+1+a+1+b+1+c) ≤
      795*p+293*(p+1+a+1+b)+1001*B+500*(K.log2+17) := by
  have ht := h.limite he (bits hx (p+1)) (bits hy (p+1))
  unfold extra at ht
  omega

#check Lectura.limite
#print axioms Lectura.limite
#print axioms Lectura.tiempos
end Camaleonas.Doble
