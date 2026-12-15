/- Las cuatro posiciones de un bloque. En la posición i se conserva
   el factor 3 de cada impar ya leído y se suma exactamente un par. -/
import RegresoBloque
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 2800000
attribute [local irreducible] iterar peso T
local instance (d : Nat) : Decidable (FaseBloque d) := by unfold FaseBloque; infer_instance

def marca (i : Nat) := if i=0 then 8 else if i=1 then 12 else if i=2 then 18 else 27

theorem posicionMarcada {x i b : Nat} (f : 11*(x+1)+27=16*b) (a : i<4) :
    peso (i+1) x=i ∧ ∃ d, FaseBloque d ∧ d=marca i ∧
     2^(i+1)*(11*(iterar (i+1) x+1)+d)=3^i*(11*(x+1)+27) := by
  have impar : ∀ z, z%2=1 → T z=(3*z+1)/2 := by intro z u; unfold T; split <;> omega
  have h : x%2=0 := by omega
  have k : T x=x/2 := by unfold T; rw [if_pos h]
  have l : T x%2=1 := by omega
  have g : T (T x)=(3*T x+1)/2 := impar _ l
  have m : T (T x)%2=1 := by omega
  have e : T (T (T x))=(3*T (T x)+1)/2 := by
    exact impar _ m
  have u : T (T (T x))%2=1 := by omega
  have v : T (T (T (T x)))=(3*T (T (T x))+1)/2 := by
    exact impar _ u
  have p : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases p with rfl|rfl|rfl|rfl
  · refine ⟨?_,8,by decide,by decide,?_⟩ <;> simp only [peso,iterar,Nat.reducePow] <;> omega
  · refine ⟨?_,12,by decide,by decide,?_⟩ <;> simp only [peso,iterar,Nat.reducePow] <;> omega
  · refine ⟨?_,18,by decide,by decide,?_⟩ <;> simp only [peso,iterar,Nat.reducePow] <;> omega
  · refine ⟨?_,27,by decide,by decide,?_⟩ <;> simp only [peso,iterar,Nat.reducePow] <;> omega

theorem posicionBloque {x i b : Nat} (f : 11*(x+1)+27=16*b) (a : i<4) :
    peso (i+1) x=i ∧ ∃ d, FaseBloque d ∧
     2^(i+1)*(11*(iterar (i+1) x+1)+d)=3^i*(11*(x+1)+27) := by
  obtain ⟨p,d,l,_,e⟩ := posicionMarcada f a
  exact ⟨p,d,l,e⟩

theorem dentroBloque {x E i : Nat} (a : i<4)
    (r : 2^(4*(E+1)) ∣ 11*(x+1)+27) :
    peso (4*E+(i+1)) x=3*E+i ∧ ∃ d, FaseBloque d ∧
    3^(3*E) ∣ 11*(iterar (4*E+(i+1)) x+1)+d := by
  obtain ⟨b,u⟩ := r
  rw [Nat.mul_add 4,Nat.pow_add,Nat.mul_assoc] at u
  have q := bloquesSalida u
  have f : 11*(iterar (4*E) x+1)+27=16*(3^(3*E)*b) := by
    rw [q.2,show (2:Nat)^(4*1)=16 by decide]
    ac_rfl
  obtain ⟨p,d,l,v⟩ := posicionBloque f a
  rw [sumaPesos,q.1,p,Salidas.sumar]
  refine ⟨rfl,d,l,?_⟩
  have g : Nat.Coprime (3^(3*E)) (2^(i+1)) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  apply g.dvd_of_dvd_mul_left
  rw [v,q.2]
  exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _

#print axioms posicionMarcada
#print axioms posicionBloque
#print axioms dentroBloque
end RamaImpar
