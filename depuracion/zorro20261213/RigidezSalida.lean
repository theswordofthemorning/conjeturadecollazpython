/- Ratón y Leonas. Invertir una visita afín tras una racha larga.
   La distancia es a una potencia de tres por q en la coordenada x+1. -/
import RamaAfin
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 2200000
attribute [local irreducible] iterar peso T

def dist (x y : Nat) := (x-y)+(y-x)

theorem escalaDist (a x y : Nat) : dist (a*x) (a*y)=a*dist x y := by
  simp only [dist,Nat.mul_add,Nat.mul_sub]

theorem errorAumentado (h x : Nat) :
    3^(peso h x)*(x+1) ≤ 2^h*(iterar h x+1) ∧
    2^h*(iterar h x+1) ≤ 3^(peso h x)*(x+1)+3^h := by
  induction h with
  | zero => simp [iterar,peso]
  | succ h ih =>
    rw [(ultimo h x).1,(ultimo h x).2,Nat.pow_add,Nat.pow_succ,Nat.pow_succ]
    have t := Nat.pow_le_pow_left (by decide : 2≤3) h
    rcases marcha (iterar h x) with ⟨l,e⟩|⟨l,e⟩
    · rw [l, Nat.pow_zero,Nat.mul_one]
      have := congrArg (fun a => 2^h*a) e
      constructor <;> grind
    · rw [l, Nat.pow_one]
      have := congrArg (fun a => 2^h*a) e
      constructor <;> grind

theorem cerca {h v x z : Nat} (a : iterar h v=iterar h x)
    (b : 3^(peso h v)*z=3^(peso h x)*(x+1)) :
    3^(peso h v)*dist (v+1) z ≤ 3^h := by
  have p := errorAumentado h v
  have q := errorAumentado h x
  rw [a] at p
  rw [← escalaDist,b]
  unfold dist
  omega

theorem lejos {j m z c : Nat} (hc : c≤peso j m) (hz : 3^c ∣ z)
    (d : iterar j m+1 ≠ z) :
    3^c ≤ 2^c*3^(j-peso j m)*dist (iterar j m+1) z := by
  induction j generalizing c z with
  | zero =>
    rw [peso] at hc
    rw [show c=0 by omega]
    simp only [peso,Nat.sub_zero,Nat.pow_zero,Nat.one_mul,dist]
    omega
  | succ j ih =>
    rw [(ultimo j m).1] at d ⊢
    rw [(ultimo j m).2] at hc ⊢
    rcases marcha (iterar j m) with ⟨l,e⟩|⟨l,e⟩
    · rw [l,Nat.add_zero (peso j m)] at hc ⊢
      have v : dist (iterar j m+1) (2*z) ≤ 3*dist (T (iterar j m)+1) z := by
        unfold dist
        omega
      have t := ih hc (show 3^c ∣ 2*z from Nat.dvd_mul_left_of_dvd hz _) (by omega)
      have b := cantidad j m
      rw [show j+1-peso j m=j-peso j m+1 by omega,Nat.pow_succ 3,
          ←Nat.mul_assoc,Nat.mul_assoc _ 3]
      exact Nat.le_trans t (Nat.mul_le_mul_left _ v)
    · rw [l] at hc ⊢
      cases c with
      | zero =>
        have p := Nat.pow_pos (n:=j+1-(peso j m+1)) (by decide : 0<3)
        have q : 0 < dist (T (iterar j m)+1) z := by unfold dist; omega
        simp only [Nat.pow_zero,Nat.one_mul]
        exact Nat.mul_pos p q
      | succ c =>
        obtain ⟨u,rfl⟩ := hz
        rw [Nat.pow_succ',Nat.mul_assoc] at d ⊢
        have t := ih (c:=c) (by omega) (z:=2*(3^c*u))
          (by exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _) (by omega)
        have v : 3*dist (iterar j m+1) (2*(3^c*u)) =
            2*dist (T (iterar j m)+1) (3*(3^c*u)) := by unfold dist; omega
        rw [Nat.add_sub_add_right,Nat.pow_succ' (m:=2)]
        have q := Nat.mul_le_mul_left 3 t
        rw [← Nat.mul_assoc 3 (2^c*_), Nat.mul_comm 3 (2^c*_), Nat.mul_assoc _ 3, v] at q
        exact Nat.le_trans q (Nat.le_of_eq (by ac_rfl))

#print axioms errorAumentado
#print axioms cerca
#print axioms lejos
end RamaImpar
