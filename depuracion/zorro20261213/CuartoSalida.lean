/- Racha impar y salida PI seguida de pares.
   El término formal se escribe con el signo cambiado y denominador 2^d. -/
import RachasSinTope
namespace CuartoSalida
set_option maxHeartbeats 1400000

inductive Termino : Nat → Nat → Int → Prop where
  | inicio : Termino 0 0 1
  | par {d w z} : Termino d w z → Termino (d+1) w z
  | impar {d w z} : Termino d w z → Termino (d+1) (w+1) (3*z-2^d)

theorem hueco {d w z} (t : Termino d w z) :
    z=2^d ∨ 2*z=2^d ∨ 4*z≤2^d := by
  induction t with
  | inicio => decide
  | @par d w z t ih =>
    have a : (0:Int) < 2^d := by exact Int.pow_pos (by decide)
    rw [Int.pow_succ]
    omega
  | @impar d w z t ih =>
    have a : (0:Int) < 2^d := by exact Int.pow_pos (by decide)
    rw [Int.pow_succ]
    omega

theorem grande {d : Nat} (p : 2≤d) : (4:Int)≤2^d := by
  have e := Nat.pow_le_pow_right (n:=2) (by decide) p
  have a : ((2^d : Nat) : Int) = 2^d := by simp
  rw [←a]
  omega

theorem izquierdo {d w z} (p : 2≤d) (t : Termino d w z) :
    3*z≠1+2^d ∧ 3*z≠1+2*2^d := by
  have := grande p
  have := hueco t
  omega

theorem centro {d w z} (t : Termino d w z) (a : z=1) : w≤1 := by
  induction t with
  | inicio => decide
  | par _ ih => exact ih a
  | @impar d w z t ih =>
    have e := hueco t
    by_cases b : 2≤d
    · have := grande b
      omega
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
    · simp at a
      omega
    · have eq : z=1 := by simp at a; omega
      cases t with
      | par h => cases h; decide
      | impar h => cases h; simp at eq

-- El caso distinto de uno en el sentido inverso no puede acercarse a uno.
theorem contrae {z u : Nat} (a : 1<z) (e : 3*u=2*z+1) :
    1<u ∧ 4*u≤3*z := by omega

theorem izquierdas {d q A X : Nat} (g : 2^d*X+1=3*A)
    (r : X%3=q) : q=1 ∨ q=2 := by
  have z : X%3≠0 := by
    intro t
    have f : (2^d*X)%3=0 := by rw [Nat.mul_mod,t]; simp
    omega
  omega

theorem margen : 2^7*27^50 ≤ 2*32^50 ∧
    2*12000*27^100*10000 < 11*32^100 ∧
    81*4^16*4^13 < 12000*15^13 := by decide +kernel

#print axioms hueco
#print axioms izquierdo
#print axioms centro
#print axioms contrae
#print axioms izquierdas
#print axioms margen
end CuartoSalida
