import CodexBTodoBloque

/- Codex B · El tamaño que se paga al imponer un peso y dejar
   crecer la fecha. Vale para todo camino, con cualquier destino. -/
namespace CodexBTamanoSocio
open Salidas Reinicios CodexBTrazo CodexBUveReal IgualdadIdentitaria
variable {x y d w b : ℕ}

theorem coste (d x : ℕ) : 2^d*iterar d x≤4^peso d x*x := by
  induction d generalizing x with
  | zero => simp [iterar,peso]
  | succ d ih =>
    have f : 2*T x≤4^(x%2)*x := by
      rcases show x%2=0 ∨ x%2=1 by omega with h|h <;> rw [h] <;>
        norm_num [T,h] <;> omega
    rw [iterar,peso,pow_succ',add_comm (x%2),pow_add]
    calc
      _ = 2*(2^d*iterar d (T x)) := by ring
      _ ≤ 2*(4^(peso d (T x))*T x) := Nat.mul_le_mul_left _ (ih _)
      _ = 4^(peso d (T x))*(2*T x) := by ring
      _ ≤ _ := by rw [mul_assoc];exact Nat.mul_le_mul_left _ f

theorem limites (g : Trazo d w x y) :
    3^w*x≤2^d*y ∧ 2^d*y≤4^w*x ∧ camino (d+w) x=y := by
  rw [←g.1,←g.2]
  exact ⟨BasesPadres.cota d x,coste d x,atajo x d⟩

theorem amplifica (g : Trazo d w x y) (u : 2*w+b≤d) : 2^b*y≤x := by
  have a := (limites g).2.1
  have h : 4^w*(2^b*y)≤4^w*x := calc
    _ = 2^(2*w+b)*y := by rw [pow_add,pow_mul,mul_assoc];rfl
    _ ≤ 2^d*y := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) u)
    _ ≤ _ := a
  exact Nat.le_of_mul_le_mul_left h (by positivity)

theorem lejos (g : Trazo d w x y) (p : 0<y) (u : 2*w+b≤d) : 2^b≤x :=
  (Nat.le_mul_of_pos_right _ p).trans (amplifica g u)

end CodexBTamanoSocio

#print axioms CodexBTamanoSocio.limites
#print axioms CodexBTamanoSocio.amplifica

