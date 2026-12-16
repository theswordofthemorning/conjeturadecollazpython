/- Prefijo de pares que separa de todos los R^d a la vez. -/
import ParesCuarto
namespace AlturaTodos
open Salidas Reinicios
set_option maxHeartbeats 1600000

theorem techo (b x : Nat) :
    2^b*iterar b x ≤ 2^(2*peso b x)*x ∧ (0<x → 0<iterar b x) := by
  induction b generalizing x with
  | zero => simp [peso,iterar]
  | succ b ih =>
    obtain ⟨a,p⟩ := ih (T x)
    have m : 2*T x≤2^(2*(x%2))*x := by
      rcases AlturaVecinas.marcha x with ⟨e,g⟩|⟨e,g⟩ <;> rw [e] <;> omega
    have f := Nat.mul_le_mul_left (2^(2*peso b (T x))) m
    rw [peso,iterar,Nat.mul_add,Nat.pow_add,Nat.pow_succ]
    constructor
    · grind
    · intro h
      apply p
      unfold T
      split <;> omega

theorem fuerza {x d : Nat} (p : 0<x) (r : 4*x+1=9^d) (b : Nat) :
    b≤2*(2*d+peso b x) := by
  have y : x≤2^(4*d) := by
    rw [Nat.pow_mul]
    have := Nat.pow_le_pow_left (by decide : 9≤2^4) d
    omega
  obtain ⟨a,g⟩ := techo b x
  have c := Nat.le_trans (Nat.le_mul_of_pos_right (2^b) (g p)) a
  have e := Nat.le_trans c (Nat.mul_le_mul_left _ y)
  rw [←Nat.pow_add] at e
  apply Nat.le_of_not_gt
  intro w
  have t := Nat.pow_le_pow_right (n:=2) (by decide)
    (show 2*peso b x+4*d+1≤b by omega)
  rw [Nat.pow_succ] at t
  have := Nat.two_pow_pos (2*peso b x+4*d)
  omega

theorem margen {h b u v r d : Nat} (a : 4000≤h)
    (p : b=159*h/1000) (q : b≤2*(2*d+r))
    (e : 8000*u≤4000*(h-b)+h) (f : 4000*(h-b)≤8000*v+h) :
    u+79*h/1000<2*d+r+v ∧ 4*v≥h ∧ 1000*(h-b)≥841*h := by omega

#print axioms techo
#print axioms fuerza
#print axioms margen
end AlturaTodos
