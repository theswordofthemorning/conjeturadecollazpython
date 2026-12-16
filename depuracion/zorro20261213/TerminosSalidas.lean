/- Un término formal alcanza un entero exactamente por una trayectoria física. -/
import SalidasLargas

namespace TerminosSalidas
open Salidas Reinicios SalidasLargas
set_option maxHeartbeats 2000000
attribute [local irreducible] iterar peso T

theorem quitar (d : Nat) (a b : Int) (p : 3*a=2^d*b) : ∃ u, b=3*u := by
  induction d generalizing a with
  | zero => exact ⟨a,by simpa using p.symm⟩
  | succ d ih =>
    rw [Int.pow_succ', Int.mul_assoc] at p
    exact ih (a/2) (by omega)

theorem legal {z d w C} (t : Paso z d w C) (x : Nat) {y : Nat}
    (h : 3^w*((x:Int)-z)+C=2^d*(y:Int)) :
    iterar d x=y ∧ peso d x=w := by
  induction t generalizing y with
  | inicio => simp [iterar,peso] at *; omega
  | @par d w C t ih =>
    rw [Int.pow_succ,Int.mul_assoc] at h
    obtain ⟨a,b⟩ := ih (y:=2*y) (by simpa using h)
    rw [(AlturaVecinas.ultimo d x).1,(AlturaVecinas.ultimo d x).2,a,b]
    unfold T
    split <;> omega
  | @impar d w C t ih =>
    have e : 3*(3^w*((x:Int)-z)+C)=2^d*(2*(y:Int)-1) := by
      rw [Int.pow_succ' 3,Int.mul_assoc 3,Int.pow_succ 2] at h
      rw [Int.mul_sub (2^d),Int.mul_one,←Int.mul_assoc (2^d)]
      omega
    obtain ⟨u,hu⟩ := quitar _ _ _ e
    let v := u.toNat
    have hv : (u:Int)=v := by unfold v; omega
    have f : 3^w*((x:Int)-z)+C=2^d*(v:Int) := by
      rw [hu,hv,Int.mul_left_comm (2^d) 3] at e
      omega
    obtain ⟨a,b⟩ := ih f
    rw [(AlturaVecinas.ultimo d x).1,(AlturaVecinas.ultimo d x).2,a,b]
    unfold T
    split <;> omega

theorem mismo {z d u v C} (a : Paso z d u C) (b : Paso z d v C) {x y t : Nat}
    (p : 3^u*((x:Int)-z)+C=2^d*(t:Int))
    (q : 3^u*((x:Int)-z)=3^v*((y:Int)-z)) :
    iterar d x=iterar d y ∧ peso d x=u ∧ peso d y=v := by
  obtain ⟨g,h⟩ := legal a x p
  rw [q] at p
  obtain ⟨j,k⟩ := legal b y p
  exact ⟨g.trans j.symm,h,k⟩

#print axioms quitar
#print axioms legal
#print axioms mismo
end TerminosSalidas
