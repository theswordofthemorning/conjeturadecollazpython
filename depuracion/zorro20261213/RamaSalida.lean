/- La rama siempre termina para un natural. Al leer el primer par, la
   obstrucción al centro y a la derecha pasa al estado C₁. -/
import RamaAfin
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 1000000
attribute [local irreducible] iterar peso T

theorem racha (s x : Nat) :
    (∀ i<s, iterar i x%2=1) ↔ 2^s ∣ x+1 := by
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    constructor
    · intro a
      have v : x%2=1 := by simpa only [iterar] using a 0 (by omega)
      have u : 2^s ∣ T x+1 := (ih _).mp (fun i hi => by
        simpa only [iterar] using a (i+1) (by omega))
      have c : Nat.Coprime (2^(s+1)) 3 := (by decide : Nat.Coprime 2 3).pow_left _
      apply c.dvd_of_dvd_mul_left
      rw [show 3*(x+1)=2*(T x+1) by unfold T; split <;> omega,Nat.pow_succ']
      exact Nat.mul_dvd_mul_left 2 u
    · rintro ⟨q,hq⟩
      rw [Nat.pow_succ',Nat.mul_assoc] at hq
      have e : T x+1=2^s*(3*q) := by
        rw [show 2^s*(3*q)=3*(2^s*q) by ac_rfl]
        unfold T
        split <;> omega
      intro i hi
      cases i with
      | zero => rw [iterar]; omega
      | succ i =>
        rw [iterar]
        exact (ih (T x)).mpr ⟨3*q,e⟩ i (by omega)

theorem finita (x : Nat) : ∃ i<x+1, iterar i x%2=0 := by
  apply Classical.byContradiction
  intro no
  have a := (racha (x+1) x).mp (fun i hi => by
    have h : iterar i x%2 ≠ 0 := fun b => no ⟨i,hi,b⟩
    omega)
  have := Nat.le_of_dvd (by omega) a
  have h := Nat.lt_two_pow_self (n:=x+1)
  omega

theorem ultimoPar {h p y m j : Nat} (hh : 18≤h) (hp : h≤p+3)
    (r : y%3=1) (a : Alcanza (h+1) p y m j) :
    ∃ k, j=k+1 ∧ Alcanza h p (2*y) m k := by
  obtain ⟨e,w,c⟩ := a
  cases j with
  | zero =>
    simp only [peso,Nat.sub_zero,Nat.pow_zero,Nat.one_mul] at c
    have g := grande (h+1) (by omega)
    have u := Nat.pow_le_pow_right (n:=3) (by decide) (show h+1-5≤p by omega)
    omega
  | succ j =>
    rw [(ultimo j m).1] at e
    rw [(ultimo j m).2] at w c
    rcases marcha (iterar j m) with ⟨l,u⟩|⟨l,u⟩
    · rw [l,Nat.add_zero (peso j m),Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ _ h] at c
      exact ⟨j,rfl,by omega,by omega,by omega⟩
    · omega

theorem primerPar {n h p x : Nat} (hh : 18≤h) (hp : h≤p+3)
    (c : Cerrada n h p x) (a : x%3=2) (b : x%2=0) :
    (∀ m j, Alcanza (h+1) p (T x) m j → m=n ∧ j=h+1) ∧
    (∀ m j, ¬Alcanza (h+1) (p+1) (3*T x+1) m j) := by
  have l : 2*T x=x := by unfold T; rw [if_pos b]; omega
  constructor
  · intro m j v
    obtain ⟨k,e,u⟩ := ultimoPar hh hp (by omega) v
    rw [l] at u
    have := c.1 m k u
    omega
  · intro m j v
    obtain ⟨k,e,u⟩ := ultimoPar hh (by omega) (by omega) v
    rw [show 2*(3*T x+1)=3*x+2 by omega] at u
    exact c.2 m k u

#print axioms racha
#print axioms finita
#print axioms ultimoPar
#print axioms primerPar
end RamaImpar
