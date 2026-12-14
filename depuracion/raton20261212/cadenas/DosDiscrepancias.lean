/- Se elimina el valor de las dos entradas en el primer desacuerdo. -/
import TramoDoble
namespace Camaleonas.Doble
open Salidas TresUnos
variable {x y b : ℕ}

theorem impar {x : ℕ} (hx : x%2=1) : 2*(T x:ℤ)=3*(x:ℤ)+1 := by
  rw [Movil.paso_lineal,hx,pow_one]; norm_num

theorem par {x : ℕ} (hx : x%2=0) : 2*(T x:ℤ)=(x:ℤ) := by
  rw [Movil.paso_lineal,hx,pow_zero]; norm_num

def residuo (b q : ℕ) (z : ℤ) := 4*z+2*2^b-3^q

theorem residuo_impar (b q : ℕ) (z : ℤ) : Odd (residuo b q z) := by
  have hh : Odd ((3:ℤ)^q) := Odd.pow (by rw [Int.odd_iff]; decide)
  rw [Int.odd_iff] at hh ⊢
  unfold residuo
  omega

theorem residuo_cota {q : ℕ} {z : ℤ} (hq : q≤b) (hz : z.natAbs≤3^b) :
    (residuo b q z).natAbs≤7*3^b := by
  have ht := Int.natAbs_sub_le (4*z+2*2^b) (3^q)
  have hu := Int.natAbs_add_le (4*z) (2*2^b)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow] at hu
  rw [Int.natAbs_pow] at ht
  norm_num at hu ht
  have := Nat.pow_le_pow_left (by decide : 2≤3) b
  have := Nat.pow_le_pow_right (by decide : 0<3) hq
  unfold residuo
  omega

theorem eliminar (hx : x%2=1) (hy : y%2=0) (h : Corte b (T x) (T y)) :
    ∃ w : ℤ, Odd w ∧ w.natAbs≤7*3^b ∧
    let q := peso b (T x)
    let Z := w-3^(q+1)*((x:ℤ)-y)
    let f := (2:ℤ)^(b+2)*((salir b (T x):ℤ)-salir b (T y))
    (f = Z+8*3^q*((T x:ℤ)-T y) ∨ -f=Z) := by
  obtain ⟨z,hz,h1,h2⟩ := resto_comun h.comunes
  let q := peso b (T x)
  refine ⟨residuo b q z,residuo_impar ..,residuo_cota (PasoGiro.longitud_peso _ _) hz,?_⟩
  dsimp only [residuo,q]
  rw [salida,salida,pow_add,pow_succ]
  have hm := h.difieren
  rcases (show iterar b (T x)%2=1 ∨ iterar b (T x)%2=0 by omega) with hu|hu
  · left
    have hv := par (show iterar b (T y)%2=0 by omega)
    linear_combination 2*2^b*impar hu - 2*2^b*hv + 6*h1 - 2*h2 -
      3^peso b (T x)*impar hx + 3*3^peso b (T x)*par hy
  · right
    have hv := impar (show iterar b (T y)%2=1 by omega)
    linear_combination 2*2^b*hv - 2*2^b*par hu + 6*h2 - 2*h1 -
      3^peso b (T x)*impar hx + 3*3^peso b (T x)*par hy

#print axioms eliminar
end Camaleonas.Doble
