/- La potencia de 3 procede del sufijo común que empieza tras d
   posiciones. En la norma real basta la estimación por duplicación. -/
import RelacionesSeparadas
namespace Camaleonas.Subespacios
open Salidas TresUnos PasoGiro Finset
variable {n x y b u t d : ℕ}

theorem tres_comun (h : desacuerdos t x y=0) :
    3^peso t x ∣ (iterar t x - iterar t y + (iterar t y - iterar t x)) := by
  have hd : (3:ℤ)^peso t x ∣ 2^t*((iterar t x:ℤ)-iterar t y) := by
    rw [sin_discrepar h]; exact dvd_mul_right _ _
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow] at hd
  have he : ((iterar t x:ℤ)-iterar t y).natAbs =
      (iterar t x - iterar t y + (iterar t y - iterar t x)) := by omega
  rw [he] at hd
  exact (Nat.Coprime.pow (peso t x) t (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left hd

theorem tres_fila (hu : u+d≤t) (ht : t≤n)
    (hv : ∀ v, u+d≤v → v<t → ¬ Distinta x y v) :
    3^(n-peso (u+d) x) ∣ factor n x y t := by
  have hh : desacuerdos (t-(u+d)) (iterar (u+d) x) (iterar (u+d) y)=0 := by
    rw [cantidad_desacuerdos]
    apply sum_eq_zero
    intro i hi
    rw [←sumar,←sumar,if_pos]
    have := mem_range.mp hi
    exact not_ne_iff.mp (hv _ (Nat.le_add_right _ _) (by omega))
  have hd := tres_comun hh
  rw [←sumar,←sumar,Nat.add_sub_of_le hu] at hd
  have hp := producto_pesos (u+d) (t-(u+d)) x
  rw [Nat.add_sub_of_le hu] at hp
  have he : n-peso (u+d) x=n-peso t x+peso (t-(u+d)) (iterar (u+d) x) := by
    have := longitud_peso t x
    omega
  rw [he,pow_add]
  exact mul_dvd_mul (dvd_refl _) hd

theorem altura (hb : b≤n) (hx : x<2^b) (hy : y<2^b) (ht : t≤n) :
    coord n x y t ≤ 2^(5*n) := by
  have hi := salida_bits hx t
  have hj := salida_bits hy t
  have h1 : 3^(n-peso t x)≤2^(2*n) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 3≤2^2) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have h2 : iterar t x - iterar t y + (iterar t y - iterar t x)≤2^(2*n) :=
    Nat.le_trans (by omega : _≤2^(b+t)) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [show 5*n=n+(2*n+2*n) by omega,pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ht) (Nat.mul_le_mul h1 h2)

#print axioms tres_comun
#print axioms tres_fila
#print axioms altura
end Camaleonas.Subespacios
