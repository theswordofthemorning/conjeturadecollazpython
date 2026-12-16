/- Prefijo sesgado y continuación física. Los dos controles finitos de tablas,
   la concentración y el paso a dos relojes son externos a este módulo. -/
import LeyComun
namespace ContinuacionReal
open Salidas TresUnos

set_option maxHeartbeats 3000000

-- Filas con salto. P(i+1)-P(i)=g y P(i)-P(i-1)=b.
-- U y F están en la misma escala que la unidad d.
theorem deriva {d p g b u v w f : Int}
    (fila : 3*d+2*v+w ≤ 3*u+3*f) (paso : 2*g-b = 3*f) :
    3*(p-u)+3*d ≤ 2*(p+g-v)+(p-b-w) := by omega

theorem comun {d p u v w e : Int}
    (fila : 3*d+2*v+w ≤ 3*u+3*e) :
    3*(p-u)+3*(d-e) ≤ 2*(p-v)+(p-w) := by omega

theorem excepcional {e v w : Int} (a : v ≤ e+2) (b : w ≤ e+2)
    (c : v ≤ e-1 ∨ w ≤ e-1) : 3+2*v+w ≤ 3*(e+2) := by omega

theorem cargas :
    100*(326511524293+300000000) < 213*512*300000000 ∧
    10000*341 < 300000000 ∧
    3*213*1563*10000 < 9999*100*10000 := by decide

-- Suma sin normalizar en el árbol inverso, con los múltiplos de tres excluidos.
def masa : Nat → Nat → Nat
  | 0, y => if y%3 = 0 then 0 else 1
  | h+1, y => 71*masa h (2*y) + (if y%3 = 2 then 87*masa h ((2*y-1)/3) else 0)

theorem cota (v : Nat → Nat) (m : Nat)
    (inicio : ∀ y, y%3 ≠ 0 → m ≤ v y)
    (fila : ∀ y, 4*(71*v (2*y)+(if y%3 = 2 then 87*v ((2*y-1)/3) else 0)) ≤ 401*v y)
    (h y : Nat) : 4^h*m*masa h y ≤ 401^h*v y := by
  induction h generalizing y with
  | zero =>
    simp only [masa, Nat.pow_zero, Nat.one_mul]
    split
    · simp
    · simp [inicio y (by assumption)]
  | succ h ih =>
    have aux (z : Nat) : 4^h*m*masa h z ≤ 401^h*v z := ih z
    have paso : 4^h*m*masa (h+1) y ≤
        401^h*(71*v (2*y)+(if y%3 = 2 then 87*v ((2*y-1)/3) else 0)) := by
      rw [masa, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm _ 71,
          Nat.mul_left_comm (401^h) 71]
      apply Nat.add_le_add (Nat.mul_le_mul_left 71 (aux (2*y)))
      split
      · rw [Nat.mul_left_comm _ 87, Nat.mul_left_comm (401^h) 87]
        exact Nat.mul_le_mul_left 87 (aux _)
      · simp
    calc
      _ = 4*(4^h*m*masa (h+1) y) := by simp only [Nat.pow_succ', Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left 4 paso
      _ = 401^h * (4 * _) := by rw [Nat.mul_left_comm]
      _ ≤ 401^h * (401 * v y) := Nat.mul_le_mul_left _ (fila y)
      _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]

-- La misma palabra de x se usa para cualquier número de saltos.
theorem sumar (x h l : Nat) :
    peso (h+l) x = peso h x + peso l (iterar h x) := by
  induction h generalizing x with
  | zero => simp [peso, iterar]
  | succ h ih =>
    simp only [Nat.succ_add, peso, iterar, ih]
    omega

theorem conserva {x y h l d : Nat}
    (margen : 1000*peso h x+156*h < 1000*(2*d+peso h y))
    (cola : 1000*peso l (iterar h x) ≤ 156*h) :
    peso (h+l) x < 2*d+peso (h+l) y := by
  rw [sumar, sumar]
  omega

theorem cambio :
    (401:Nat)^2000 * 200^1332 * 100^668 < 2^21 * 400^2000 * 213^1332 * 87^668 := by
  decide +kernel

theorem cola : (5:Nat)^156 * 3^94 > 2^11 * 4^250 ∧ 21 < 2*11 := by decide +kernel

#print axioms deriva
#print axioms comun
#print axioms excepcional
#print axioms cargas
#print axioms cota
#print axioms sumar
#print axioms conserva
#print axioms cambio
#print axioms cola
end ContinuacionReal
