/- Cambios entre escalas. El paso al límite está en ESCALAS.md. -/
import DosHijas
namespace IndiceOnce.Escalas
open Banda
set_option maxHeartbeats 1200000

noncomputable section
open Classical

def coste (a b : Nat) : Nat := if Une a b then 0 else 1

theorem triangular (a b c : Nat) : coste a c ≤ coste a b + coste b c := by
  unfold coste
  by_cases h : Une a b
  · by_cases g : Une b c
    · rw [if_pos (h.encadena g)]
      omega
    · rw [if_neg g]
      split <;> omega
  · rw [if_neg h]
    split <;> omega

def cuenta (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => cuenta f n + f (n+1)

def fuera (c : Nat) := cuenta (coste c)
def cambios := cuenta (fun i => coste ((i+1)/2) i)

theorem paso (c n : Nat) : 2*fuera c n≤fuera c (2*n)+cambios (2*n) := by
  unfold fuera cambios
  induction n with
  | zero => simp [cuenta]
  | succ n ih =>
    rw [cuenta,show 2*(n+1)=2*n+1+1 by omega]
    simp only [cuenta,show (2*n+1+1)/2=n+1 by omega,show (2*n+1+1+1)/2=n+1 by omega]
    have a := triangular c (2*n+1) (n+1)
    have b := triangular c (2*n+1+1) (n+1)
    have sim (x y : Nat) : coste x y=coste y x := by
      unfold coste
      have e : Une x y ↔ Une y x := ⟨Une.inv,Une.inv⟩
      simp only [e]
    rw [sim (2*n+1) (n+1)] at a
    rw [sim (2*n+1+1) (n+1)] at b
    omega

def perdida (n : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => 2*perdida n d + cambios (2^(d+1)*n)

theorem finita (c n d : Nat) :
    2^d*fuera c n ≤ fuera c (2^d*n)+perdida n d := by
  induction d with
  | zero => simp [perdida]
  | succ d ih =>
    rw [perdida,Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
    have := paso c (2^d*n)
    omega

theorem mismoTercio {m r a : Nat} (e : 3*r<m) (ha : 0<a) :
    m*(2*a-1)<2*(m*a-r) ∧ 2*(m*a-r)≤m*(2*a) ∧
    m*(3*a-1)<3*(m*a-r) ∧ 3*(m*a-r)≤m*(3*a) ∧ Une (2*a) (3*a) := by
  have p := Nat.le_mul_of_pos_right m ha
  rw [Nat.mul_sub m (2*a),Nat.mul_sub m (3*a),Nat.mul_one,Nat.mul_left_comm m 2,Nat.mul_left_comm m 3]
  exact ⟨by omega,by omega,by omega,by omega,doble_triple a ha⟩

#print axioms paso
#print axioms finita
#print axioms mismoTercio
end
end IndiceOnce.Escalas
