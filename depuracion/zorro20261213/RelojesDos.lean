/- Inversión conjunta en la coordenada X+7 y descarte en el corte 16. -/
import BaseVariable
import AlturaDos
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T

structure AlineadaDos (n H m j r k C : Nat) : Prop where
  zona : ZonaDos r k C
  altura : iterar j m+(2*C+1)=2^k*(iterar H n+7)
  pesoCabe : peso j m≤peso H n+2
  coste : 2^(j+k)*3^(peso H n+2-peso j m)≤9*2^H

theorem iniciaDos {n H m j a : Nat} (l : 2^H<3^peso H n)
    (v : Alcanza H (peso H n+2+1) (3*iterar H n+a) m j) (u : a=1 ∨ a=2) :
    ∃ i k C, AlineadaDos n H m i 1 k C := by
  obtain ⟨x,w,c⟩ := v
  obtain ⟨i,b,rfl,e,f⟩ := ultimoImpar (hayImpar l (by omega) c)
  rw [x] at f
  obtain ⟨C,z,h⟩ := arranqueDos u f
  rw [e] at w c
  rw [Nat.add_sub_add_right,show i+1+b=i+(b+1) by omega] at c
  exact ⟨i,b+1,C,z,h,by omega,c⟩

theorem pasoDos {n h m j r k C t : Nat} (v : AlineadaDos n (h+(1+t)) m j r k C)
    (l : 2^(h+(1+t))<3^peso (h+(1+t)) n) (a : t≤1) (q : t≤r)
    (e : 3*iterar h n+1=2*(t+1)*iterar (h+(1+t)) n)
    (w : peso (h+(1+t)) n=peso h n+1) :
    ∃ i g F, AlineadaDos n h m i (1-t) g F ∧ 4*F<13*2^g := by
  obtain ⟨i,b,rfl,u,f⟩ := ultimoImpar (hayImpar l (Nat.le_refl _) v.coste)
  obtain ⟨F,z,d,x⟩ := avanzaDos v.zona a q v.altura f e
  have v1 := v.pesoCabe
  have v2 := v.coste
  rw [w,u] at v1 v2
  have := v.zona.minK
  exact ⟨i,k+b-t,F,⟨z,x,by omega,retiraCoste (t:=t) (by omega) v2⟩,d⟩

theorem descartaBaseDos {n m j r k C : Nat} (v : AlineadaDos n 16 m j r k C)
    (h : 11≤peso 16 n) (l : 4*C<13*2^k) (p : SinDos n 16) (m0 : 0<m) (mn : m<n) :
    False := by
  have b : j+k≤peso j m+6 := by
    have q := Nat.le_trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by decide : 2≤3) (peso 16 n+2-peso j m))) v.coste
    rw [←Nat.pow_add] at q
    have f := v.pesoCabe
    apply Nat.le_of_not_gt
    intro t
    have g := Nat.pow_le_pow_right (n:=2) (by decide)
      (show 20≤j+k+(peso 16 n+2-peso j m) by omega)
    omega
  have g : 2^(j+k)*3^11≤3^peso j m*2^16 := by
    have v1 := Nat.mul_le_mul_right (3^peso j m) v.coste
    rw [Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel v.pesoCabe] at v1
    have v2 := Nat.le_trans (Nat.mul_le_mul_left (2^(j+k)) (Nat.pow_le_pow_right
      (by decide : 0<3) (show 13≤peso 16 n+2 by omega))) v1
    rw [show (3:Nat)^13=3^11*9 by decide,←Nat.mul_assoc,
        show 9*2^16*3^peso j m=3^peso j m*2^16*9 by ac_rfl] at v2
    exact Nat.le_of_mul_le_mul_right v2 (by decide)
  rw [Nat.pow_add,Nat.mul_assoc] at g
  obtain ⟨rfl,rfl⟩ := anclasDos v.zona l h v.altura b g
  have x := v.altura
  have w := v.pesoCabe
  apply p.2
  refine ⟨m,j+1,m0,mn,?_⟩
  unfold Alcanza
  rw [(ultimo j m).1,(ultimo j m).2,
      show iterar j m%2=1 by omega,Nat.add_sub_add_right]
  exact ⟨by unfold T; split <;> omega,by omega,v.coste⟩

#print axioms iniciaDos
#print axioms pasoDos
#print axioms descartaBaseDos
end RamaImpar
