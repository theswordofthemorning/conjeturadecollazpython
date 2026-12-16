/- Últimas cotas enteras del argumento. El lema de los arcos se da por escrito. -/
import CargoBanda
import ArbolBanda
namespace IndiceOnce.Cambios
open Semillas Copa
set_option maxHeartbeats 1500000

theorem cantidad {d Q X y : Nat}
    (p : Apta y) (l : 2^d≤128*Q^2) (h : 2^28*y*Q^7≤X) :
    ∃ f, Distintas (2^d) f ∧ ∀ i, i<2^d →
      X≤f i ∧ f i<4*X ∧ (Llega (2*f i-1) ↔ Llega y) := by
  apply muchas p
  have b : 2^(d+1)≤256*Q^2 := by rw [Nat.pow_succ]; omega
  have c := Nat.mul_le_mul_right (y*y) (Nat.pow_le_pow_left b 7)
  rw [←Nat.pow_mul,Nat.mul_comm (d+1),Nat.pow_mul,Nat.mul_pow,←Nat.pow_mul Q] at c
  have k := Nat.pow_le_pow_left h 2
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.pow_two X,Nat.pow_two y,
      Nat.mul_right_comm (2^(28*2))] at k
  exact Nat.le_trans c k

theorem masa {Q D E M r : Nat} (l : D+E+1<Q) (p : 2*r≤D+1)
    (h : 64*Q^2≤3*M+D+2*E) :
    2*r*(8*D+6*E)<M ∧ 8*D+6*E<8*Q ∧ r<Q := by
  have e : 8*D+6*E≤8*Q := by omega
  have c := Nat.mul_le_mul (show 2*r≤Q by omega) e
  rw [Nat.mul_left_comm Q 8,←Nat.pow_two] at c
  have g : Q≤Q^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem coste {D E L B Q : Nat} (d : D≤648*L*E) (e : E≤120*B)
    (q : Q≤D+E+1) : Q-1≤120*(1+648*L)*B := by
  have k := Nat.mul_le_mul_left (1+648*L) e
  rw [Nat.mul_left_comm (1+648*L) 120,←Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at k
  omega

#print axioms cantidad
#print axioms masa
#print axioms coste
end IndiceOnce.Cambios
