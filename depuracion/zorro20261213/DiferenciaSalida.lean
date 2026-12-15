/- Con una racha de impares en el centro, el déficit del visitante
   se actualiza sin mirar el resto de las cifras de los orígenes. -/
import DemoraCopa
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 2700000
attribute [local irreducible] iterar peso T

def pasoD (d : Nat) := if d%2=0 then 3*d/2 else d/2

def queda : Nat → Nat → Nat
  | 0,d => d
  | l+1,d => queda l (pasoD d)

def gastados : Nat → Nat → Nat
  | 0,_ => 0
  | l+1,d => d%2+gastados l (pasoD d)

theorem sigueD {l d y b : Nat} (a : y+1+d=2^l*b) :
    iterar l y+1+queda l d=3^(peso l y)*b ∧
    peso l y+gastados l d=l := by
  induction l generalizing d y b with
  | zero => simp [iterar,queda,peso,gastados] at *; exact a
  | succ l ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at a
    rw [iterar,peso,queda,gastados,Nat.pow_add 3]
    rcases marcha y with ⟨e,f⟩|⟨e,f⟩
    · have w : d%2=1 := by omega
      have g : T y+1+pasoD d=2^l*b := by unfold pasoD; split <;> omega
      have u := ih g
      rw [e,w,Nat.pow_zero,Nat.one_mul]
      constructor <;> omega
    · have w : d%2=0 := by omega
      have g : T y+1+pasoD d=2^l*(3*b) := by
        rw [Nat.mul_left_comm]
        unfold pasoD
        split <;> omega
      have u := ih g
      rw [e,w,Nat.pow_one,Nat.mul_comm 3 (3^_),Nat.mul_assoc]
      constructor <;> omega

theorem coincideD {l d e x y : Nat} (r : 2^l ∣ x+1)
    (a : y+1+d=3^e*(x+1)) :
    (iterar l y=iterar l x ∧ peso l y+e=l) ↔
    (queda l d=0 ∧ gastados l d=e) := by
  obtain ⟨b,u⟩ := r
  have g := unos u
  rw [u,Nat.mul_left_comm] at a
  obtain ⟨m,n⟩ := sigueD a
  rw [←Nat.mul_assoc,←Nat.pow_add] at m
  constructor
  · rintro ⟨f,t⟩
    rw [t] at m
    omega
  · rintro ⟨f,t⟩
    rw [show peso l y+e=l by omega] at m
    omega

theorem recortaD {l d k : Nat} (q : queda l d=0) (lk : l≤k) :
    queda k d=0 ∧ gastados k d=gastados l d := by
  induction l generalizing d k with
  | zero =>
    rw [queda] at q
    subst d
    induction k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih => simpa [queda,pasoD,gastados] using ih
  | succ l ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [queda] at q
      have t := ih q (by omega : l≤k)
      rw [queda,gastados,gastados,t.1,t.2]
      exact ⟨rfl,rfl⟩

#print axioms sigueD
#print axioms coincideD
#print axioms recortaD
end RamaImpar
