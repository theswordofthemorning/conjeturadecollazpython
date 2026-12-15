/- Un prefijo largo se puede imponer. Si el mismo entero lo prolongara
   indefinidamente, su órbita crecería por encima de toda cota. -/
import DosEntrePares
namespace RamaImpar.Dos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 2200000
attribute [local irreducible] iterar peso T

theorem tresPasos {n h H : Nat} (l : Separados n H) (a : 16≤h) (b : h+3≤H) :
    9*iterar h n + 5 ≤ 8*iterar (h+3) n := by
  have e := l (h+1) (by omega) (by omega)
  have f := l (h+2) (by omega) (by omega)
  have d : iterar (h+1) n%2=0 → iterar h n%2=0 → False := by
    intro u v
    have := (e u).2 h a (by omega) v
    omega
  have t : iterar (h+2) n%2=0 → iterar h n%2=0 → False := by
    intro u v
    have := (f u).2 h a (by omega) v
    omega
  have w : iterar (h+2) n%2=0 → iterar (h+1) n%2=0 → False := by
    intro u v
    have := (f u).2 (h+1) (by omega) (by omega) v
    omega
  have x := marcha (iterar h n)
  have y := marcha (iterar (h+1) n)
  have z := marcha (iterar (h+2) n)
  rw [←(ultimo h n).1] at x
  rw [←(ultimo (h+1) n).1] at y
  rw [←(ultimo (h+2) n).1] at z
  rw [show h+2+1=h+3 by omega] at z
  rw [show h+1+1=h+2 by omega] at y
  rcases x with ⟨x,u⟩|⟨x,u⟩ <;> rcases y with ⟨y,v⟩|⟨y,v⟩ <;> rcases z with ⟨z,r⟩|⟨z,r⟩
  all_goals first | exact (d y x).elim | exact (t z x).elim | exact (w z y).elim | omega

theorem creceTres {n h H : Nat} (l : Separados n H) (a : 16≤h)
    (k : Nat) (b : h+3*k≤H) :
    9^k*(iterar h n+5) ≤ 8^k*(iterar (h+3*k) n+5) ∧
    iterar h n+k ≤ iterar (h+3*k) n := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    have e := tresPasos (h:=h+3*k) l (by omega) (by omega)
    rw [show h+3*(k+1)=h+3*k+3 by omega]
    refine ⟨?_,by omega⟩
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_right_comm,Nat.mul_right_comm (8^k)]
    apply Nat.le_trans (Nat.mul_le_mul_right 9 p)
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

theorem fuga {n : Nat} (l : ∀ H, Separados n H) (K : Nat) :
    ∀ h, 16+3*K≤h → K≤iterar h n := by
  intro h a
  have z := (creceTres (h:=h-3*K) (l h) (by omega) K (by omega)).2
  rw [Nat.sub_add_cancel (by omega)] at z
  omega

#print axioms tresPasos
#print axioms creceTres
#print axioms fuga
end RamaImpar.Dos
