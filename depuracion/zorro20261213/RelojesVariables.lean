/- Coste y paso inverso para dos relojes con el mismo número de
   impares retirados desde el punto de comparación. -/
import Alineacion
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 2600000
attribute [local irreducible] iterar peso T

structure Alineada (n H m j r k D : Nat) : Prop where
  zona : Zona r (2^k) D
  altura : iterar j m+(2*D+1)=2^k*(iterar H n+3)
  pesoCabe : peso j m≤peso H n+2
  coste : 2^(j+k)*3^(peso H n+2-peso j m)≤9*2^H

theorem hayImpar {n H m j p i : Nat} (l : 2^H<3^peso H n) (h : peso H n+2≤p)
    (c : 2^i*3^(p-peso j m)≤9*2^H) : 0<peso j m := by
  by_cases v : peso j m=0
  · rw [v,Nat.sub_zero] at c
    have t := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<3) h)
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i)) c)
    rw [Nat.pow_add] at t
    omega
  · omega

theorem iniciaRelojes {n H m j a : Nat} (l : 2^H<3^peso H n)
    (v : Alcanza H (peso H n+2+1) (3*iterar H n+a) m j) (u : a=1 ∨ a=2) :
    ∃ i k D, Alineada n H m i 2 k D := by
  obtain ⟨x,w,c⟩ := v
  obtain ⟨i,b,rfl,e,f⟩ := ultimoImpar (hayImpar l (by omega) c)
  rw [x] at f
  obtain ⟨D,z,h⟩ := iniciaAltura u f
  rw [e] at w c
  rw [Nat.add_sub_add_right,show i+1+b=i+(b+1) by omega] at c
  exact ⟨i,b+1,D,z,h,by omega,c⟩

theorem retiraCoste {H i b k t k1 w v : Nat} (p : k+b=k1+t)
    (c : 2^(i+1+b+k)*3^(w+1+2-(v+1))≤9*2^(H+(1+t))) :
    2^(i+k1)*3^(w+2-v)≤9*2^H := by
  rw [show i+1+b+k=i+k1+(1+t) by omega,show w+1+2=w+2+1 by omega,Nat.add_sub_add_right,
      Nat.pow_add 2 (i+k1),Nat.pow_add 2 H,←Nat.mul_assoc 9,Nat.mul_right_comm] at c
  exact Nat.le_of_mul_le_mul_right c (Nat.two_pow_pos _)

theorem pasoImparRelojes {n h m j r k D : Nat}
    (a : Alineada n (h+1) m j r k D) (l : 2^(h+1)<3^peso (h+1) n)
    (u : iterar h n%2=1) :
    ∃ i b F, Alineada n h m i (r+1) b F ∧ 4*F<5*2^b := by
  obtain ⟨i,b,rfl,e,f⟩ := ultimoImpar (hayImpar l (Nat.le_refl _) a.coste)
  have h1 : 3*iterar h n+1=2*iterar (h+1) n := by
    rw [(ultimo h _).1]
    rcases marcha (iterar h n) with ⟨_,_⟩|⟨_,_⟩ <;> omega
  obtain ⟨F,z,t,g⟩ := retiraAltura a.zona a.altura f h1 (Nat.pow_add 2 b k)
  have w := a.pesoCabe
  have c := a.coste
  rw [(ultimo h _).2,u,e] at w c
  exact ⟨i,b+k,F,⟨z,g,by omega,retiraCoste (t:=0) (by omega) c⟩,t⟩

theorem pasoParRelojes {n h m j r k D : Nat}
    (a : Alineada n (h+2) m j r k D) (l : 2^(h+2)<3^peso (h+2) n)
    (u : iterar h n%2=1) (v : iterar (h+1) n%2=0) (q : 2≤r) :
    ∃ i b F, Alineada n h m i 0 b F ∧ 4*F<5*2^b := by
  obtain ⟨i,b,rfl,e,f⟩ := ultimoImpar (hayImpar l (Nat.le_refl _) a.coste)
  have h1 : 3*iterar h n+1=2*iterar (h+1) n := by
    rw [(ultimo h _).1]
    rcases marcha (iterar h n) with ⟨_,_⟩|⟨_,_⟩ <;> omega
  have h2 : 3*iterar h n+1=4*iterar (h+2) n := by
    rw [(ultimo (h+1) _).1]
    rcases marcha (iterar (h+1) n) with ⟨_,_⟩|⟨_,_⟩ <;> omega
  have g := a.zona.grande
  have s : 2*2^(b+k-1)=2^b*2^k := by
    by_cases o : k=0
    · subst k; omega
    rw [←Nat.pow_succ',Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1≤b+k),Nat.pow_add]
  obtain ⟨F,z,t,d⟩ := retiraParAltura a.zona q rfl a.altura f h2 s
  have w := a.pesoCabe
  have c := a.coste
  rw [(ultimo (h+1) _).2,v,Nat.add_zero,(ultimo h _).2,u,e] at w c
  have o : k≠0 := by intro no; subst k; omega
  exact ⟨i,b+k-1,F,⟨z,d,by omega,retiraCoste (t:=1) (by omega) c⟩,t⟩

#print axioms iniciaRelojes
#print axioms pasoImparRelojes
#print axioms pasoParRelojes
end RamaImpar
