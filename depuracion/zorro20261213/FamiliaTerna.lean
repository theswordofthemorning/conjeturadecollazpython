/- La terna se transmite a toda la progresión. Si las alturas con
   racha larga ya están atendidas, el resto admite cota uniforme. -/
import TestigoProgresion
import MesetaTerna
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 2500000
attribute [local irreducible] iterar peso T

theorem subeDos {n H : Nat} (c : HayDos n H) (t : Nat) : HayDos (n+9*2^H*t) H := by
  obtain ⟨z,e,l,r⟩ := c
  have a := subeListo l t
  have b := subeListo r t
  rw [show peso H n+3=peso H n+1+2 by omega,Nat.pow_add 3 (peso H n+1),
      Nat.mul_assoc (3^(peso H n+1)), Nat.mul_left_comm (3^(peso H n+1))] at b
  unfold HayDos
  rw [(alzarNueve H n t).1,(alzarNueve H n t).2,
      show peso H n+2=peso H n+1+1 by omega, Nat.pow_succ',Nat.mul_assoc 3]
  refine ⟨z+3^(peso H n+1)*t,by omega,?_,?_⟩
  · rwa [show z+3^(peso H n+1)*t-1=z-1+3^(peso H n+1)*t by omega]
  · rw [show 9*(z+3^(peso H n+1)*t)-1=9*z-1+3^2*(3^(peso H n+1)*t) by omega]
    exact b

theorem finDos {n H : Nat} (c : HayDos n H) :
    ∃ a, 2^a ∣ iterar H n+1 ∧ Directa n (H+a+2) := by
  obtain ⟨v,x,l,r⟩ := c
  obtain ⟨a,z,f,o⟩ := Cimas.quita (show 0<v by omega)
  subst v
  rw [Nat.mul_left_comm] at x
  rw [Nat.mul_left_comm] at r
  exact ⟨a,⟨_,x⟩,dosListos o x rfl l r⟩

theorem indiceImpar (n H K : Nat) :
    ∃ r, 2^K ∣ iterar H (n+9*2^H*r)+1 := by
  obtain ⟨r,t,f⟩ := ajustar (iterar H n+1) 0 (3^(peso H n+2)) K (imparTres _)
  refine ⟨r,t,?_⟩
  rw [(alzarNueve H n r).1]
  omega

theorem mismaRacha {n r t H K : Nat} (o : r≤t)
    (u : 2^K ∣ iterar H (n+9*2^H*r)+1)
    (v : 2^K ∣ iterar H (n+9*2^H*t)+1) :
    ∃ i, t=r+2^K*i ∧ n+9*2^H*t=n+9*2^H*r+9*2^(H+K)*i := by
  have h := Nat.dvd_sub v u
  rw [(alzarNueve H n _).1,(alzarNueve H n _).1,Nat.add_sub_add_right,
      Nat.add_sub_add_left,←Nat.mul_sub] at h
  have c : Nat.Coprime (2^K) (3^(peso H n+2)) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  obtain ⟨i,e⟩ := c.dvd_of_dvd_mul_left h
  have d : t=r+2^K*i := by omega
  exact ⟨i,d,by rw [d,Nat.mul_add,←Nat.add_assoc,Nat.pow_add]; ac_rfl⟩

theorem prolonga {n h j : Nat} (v : Directa n h) (u : h≤j) : Directa n j := by
  have := avanza v (j-h)
  rwa [Nat.add_sub_of_le u] at this

def Uniforme (n H : Nat) : Prop := ∃ d, ∀ t, Directa (n+9*2^H*t) (H+d)

theorem cubreDos {n H K R : Nat} (c : HayDos n H)
    (l : ∀ t, R≤t → 2^K ∣ iterar H (n+9*2^H*t)+1 → Directa (n+9*2^H*t) (H+K)) :
    ∀ t, Directa (n+9*2^H*t) (H+(max K (iterar H (n+9*2^H*R)+1).log2+2)) := by
  intro t
  obtain ⟨a,q,b⟩ := finDos (subeDos c t)
  by_cases f : R≤t
  · by_cases g : K≤a
    · apply prolonga (l t f (Nat.dvd_trans (Nat.pow_dvd_pow 2 g) q))
      omega
    · exact prolonga b (by omega)
  · have m : 2^a≤iterar H (n+9*2^H*R)+1 := by
      apply Nat.le_trans (Nat.le_of_dvd (by omega) q)
      rw [(alzarNueve H n t).1,(alzarNueve H n R).1]
      have := Nat.mul_le_mul_left (3^(peso H n+2)) (show t≤R by omega)
      omega
    have := (Nat.le_log2 (by omega)).2 m
    exact prolonga b (by omega)

#print axioms subeDos
#print axioms finDos
#print axioms mismaRacha
#print axioms cubreDos
end RamaImpar
