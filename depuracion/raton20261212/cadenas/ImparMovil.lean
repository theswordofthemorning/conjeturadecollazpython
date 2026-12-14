/- En cada discrepancia el error es 2^d E por un cociente de impares. -/
import ErrorMovil
namespace Camaleonas.Movil
open Salidas
variable {E : ℤ} {x d : ℕ}

theorem divisor_impar (hd : 0<d) (x : ℕ) : Odd (divisor d x) := by
  exact (Odd.pow (by rw [Int.odd_iff]; decide : Odd (3:ℤ))).sub_even
    ((by rw [Int.even_iff]; decide : Even (2:ℤ)).pow_of_ne_zero hd.ne')

theorem identidad (hm : divisor d x ∣ E) :
    divisor d x*normal E d x = E*2^d*((iterar d x:ℤ)-x) := by
  rw [normal,←mul_assoc,mul_comm (divisor d x),Int.ediv_mul_cancel hm,salto,mul_assoc]

theorem discrepancia (hd : 0<d) (hm : divisor d x ∣ E) (hu : divisor d (T x) ∣ E)
    (h : x%2 ≠ iterar d x%2) :
    ∃ u v : ℤ, Odd u ∧ Odd v ∧ v*error E d x = 2^d*E*u := by
  let f (y : ℕ) := (iterar d y:ℤ)-y
  let v := divisor d x*divisor d (T x)
  let u := 2*(divisor d x*f (T x))-3^(x%2)*divisor d (T x)*f x
  have hf : Odd (f x) := by rw [Int.odd_iff]; unfold f; omega
  refine ⟨u,v,?_,(divisor_impar hd _).mul (divisor_impar hd _),?_⟩
  · exact ((by rw [Int.even_iff]; decide : Even (2:ℤ)).mul_right _).sub_odd
      (((Odd.pow (by rw [Int.odd_iff]; decide : Odd (3:ℤ))).mul (divisor_impar hd _)).mul hf)
  · unfold v u error f
    linear_combination 2*divisor d x * identidad hu - 3^(x%2)*divisor d (T x) * identidad hm

#print axioms discrepancia
end Camaleonas.Movil
