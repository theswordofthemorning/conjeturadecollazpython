/- Cálculo de un término entero a través de una palabra formal de paridades.
   Los pasos formales no exigen que el entero inicial tenga esas paridades. -/
import CuartoSalida

namespace SalidasLargas
set_option maxHeartbeats 1800000

inductive Paso (z : Int) : Nat → Nat → Int → Prop where
  | inicio : Paso z 0 0 z
  | par {d w C} : Paso z d w C → Paso z (d+1) w C
  | impar {d w C} : Paso z d w C → Paso z (d+1) (w+1) (3*C+2^d)

theorem error {d w z C} (t : Paso z d w C) :
    w≤d ∧ 3^w*z ≤ C ∧ C+2^d≤3^w*z+3^w*2^(d-w) := by
  induction t with
  | inicio => simp
  | @par d w C t ih =>
    obtain ⟨p,h,k⟩ := ih
    rw [show d+1-w=d-w+1 by omega, Int.pow_succ,Int.pow_succ 2 (d-w),
        ←Int.mul_assoc]
    omega
  | @impar d w C t ih =>
    obtain ⟨p,h,k⟩ := ih
    rw [Nat.add_sub_add_right,Int.pow_succ 2,Int.pow_succ' 3,
        Int.mul_assoc 3,Int.mul_assoc 3]
    have : (0:Int)<2^d := Int.pow_pos (by decide)
    omega

theorem vuelve {d w C} (t : Paso (-1) d w C) : CuartoSalida.Termino d w (-C) := by
  induction t with
  | inicio => exact CuartoSalida.Termino.inicio
  | par h ih => exact ih.par
  | @impar d w C h ih =>
    rw [show -(3*C+2^d)=3*(-C)-2^d by omega]
    exact ih.impar

-- Fuera de los valores 0 y −1, una inversión impar contrae al menos a 3/4.
theorem contrae {z u : Int} (b : z≠-1) (e : 3*u+1=2*z) :
    u≠0 ∧ u≠-1 ∧ 4*u.natAbs≤3*z.natAbs := by omega

theorem duplica {z : Int} (a : z≠0) :
    2*z≠0 ∧ 2*z≠-1 ∧ (2*z).natAbs=2*z.natAbs := by omega

theorem vecino {C D c B : Int} (p : B%3≠0) (a : c=1 ∨ c=2)
    (h : D=3*C+c*B) :
    (D-c*B)/3=C ∧ D%3=c*B%3 ∧ D%3≠0 := by
  rcases a with rfl|rfl <;> omega

-- Si el derecho pesa demasiado, su izquierdo ya no puede pesar demasiado.
theorem relevo {u v w : Nat} (a : u+1<v) (b : w≤u) : w+1≤v := by omega

theorem margen : 128*32*27^64 < 3*32^64 ∧
    96000*32^2*27^128*200 < 9*32^128 ∧
    3^13*2^7>9*2^16 ∧ 2^20>9*2^16 ∧
    494787516527*200 < 99*10^12 := by decide +kernel

#print axioms error
#print axioms vuelve
#print axioms contrae
#print axioms duplica
#print axioms vecino
#print axioms relevo
#print axioms margen
end SalidasLargas
