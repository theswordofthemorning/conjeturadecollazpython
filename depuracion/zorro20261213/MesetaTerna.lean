/- La misma reducción decide C₂. Un paso de la racha coloca al
   vecino izquierdo sobre una serie de impares con un par más de margen. -/
import MesetaUniversal
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 2600000
attribute [local irreducible] iterar peso T

def HayDos (n h : Nat) : Prop :=
  ∃ z, iterar h n+1=3*z ∧
    Listo n h (peso h n+1) (z-1) ∧ Listo n h (peso h n+3) (9*z-1)

theorem deslizaDos {n H L y : Nat}
    (r : iterar H n+1=2^(L+1)*y) :
    HayDos n (H+(L+1)) ↔
      Listo n (H+1+L) (peso H n+2+L) (iterar L (2^L*y-1)) ∧
      Listo n (H+1+L) (peso H n+4+L) (iterar L (2^L*(9*y)-1)) := by
  have q := unos r
  rw [←Salidas.sumar,Nat.pow_succ',Nat.mul_assoc] at q
  have f := sumaPesos H (L+1) n
  rw [pesoUnos (show 2^(L+1) ∣ iterar H n+1 from ⟨y,r⟩)] at f
  rw [Nat.pow_succ',Nat.mul_assoc] at r
  have x := unos (by omega : 2^L*y-1+1=2^L*y)
  have g : 2^L*(9*y)=9*(2^L*y) := by ac_rfl
  have v := unos (by omega : 2^L*(9*y)-1+1=2^L*(9*y))
  rw [show 3^L*(9*y)=9*(3^L*y) by ac_rfl] at v
  unfold HayDos
  simp only [q,f]
  simp only [show H+(L+1)=H+1+L by omega,show peso H n+(L+1)+1=peso H n+2+L by omega,
    show peso H n+(L+1)+3=peso H n+4+L by omega,
    show iterar L (2^L*y-1)=3^L*y-1 by omega,show iterar L (2^L*(9*y)-1)=9*(3^L*y)-1 by omega]
  constructor
  · rintro ⟨z,b,a,c⟩
    rw [show z=3^L*y by omega] at a c
    exact ⟨a,c⟩
  · rintro ⟨a,c⟩
    exact ⟨3^L*y,rfl,a,c⟩

theorem mesetaDos {n H L K : Nat} (r : 2^L ∣ iterar H n+1)
    (b : 2^(K+1)*3^(H-peso H n+1)<3^(K+1)) :
    HayDos n (H+L) ↔ HayDos n (H+min L (K+1)) := by
  cases L with
  | zero => simp
  | succ L =>
    obtain ⟨y,t⟩ := r
    let i := min L K
    let q := 2^(L-i)*y
    have e : 2^L*y=2^i*q := by
      unfold q i
      rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le (Nat.min_le_left _ _)]
    have a : iterar H n+1=2^(i+1)*q := by
      rw [t,Nat.pow_succ',Nat.mul_assoc,e,Nat.pow_succ',Nat.mul_assoc]
    have f : 2^L*(9*y)=2^i*(9*q) := by
      rw [Nat.mul_left_comm,e,Nat.mul_left_comm]
    have d := t
    rw [Nat.pow_succ',Nat.mul_assoc] at d
    have v : 2^L*(9*y)=9*(2^L*y) := by ac_rfl
    have z := cantidad H n
    have l := cortaListo (H:=H+1) (p:=peso H n+2) (n:=n) (by omega) (by omega)
      (show 2^L ∣ 2^L*y-1+1 from ⟨y,by omega⟩) b
    have u := cortaListo (H:=H+1) (p:=peso H n+4) (n:=n) (by omega) (by omega)
      (show 2^L ∣ 2^L*(9*y)-1+1 from ⟨9*y,by omega⟩) b
    rw [show min (L+1) (K+1)=i+1 by unfold i; omega,deslizaDos t,deslizaDos a,l,u,e,f]

theorem cortaDos {n H L : Nat} (r : 2^L ∣ iterar H n+1) :
    HayDos n (H+L) ↔ HayDos n (H+min L (3*(H-peso H n+1)+1)) :=
  mesetaDos r (tresPares _ _ (by omega))

#print axioms deslizaDos
#print axioms mesetaDos
#print axioms cortaDos
end RamaImpar
