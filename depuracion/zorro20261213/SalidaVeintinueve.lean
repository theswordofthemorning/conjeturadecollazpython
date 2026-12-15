/- Una sola progresión en la salida. Los niveles 8 y 9 llegan a los
   dos lados de una terna C₂ para todos los orígenes de la progresión. -/
import SalidaProgresion
namespace RamaImpar
open Salidas Reinicios IgualdadIdentitaria
set_option maxHeartbeats 2400000
attribute [local irreducible] iterar peso T

theorem vecinoNueve {n z : Nat} (hz : 2≤z)
    (a : iterar 16 n+1=512*z) :
    ∃ m j, 0<m ∧ m<n ∧ iterar j m+1=z := by
  rcases conPar 15 n with ⟨b,hb⟩|e
  · have l : 3^16*b=512*z := (unos hb).symm.trans a
    have d := (show Nat.Coprime 512 (3^16) by decide).dvd_of_dvd_mul_left
      (show 512 ∣ 3^16*b from ⟨z,l⟩)
    obtain ⟨v,hv⟩ := d
    have c : z=3^16*v := by omega
    refine ⟨2^16*v-1,16,by omega,by omega,?_⟩
    exact (unos (by omega : 2^16*v-1+1=2^16*v)).trans c.symm
  · change 2^16*(iterar 16 n+1) ≤ 3^15*(n+2) at e
    refine ⟨z-1,0,by omega,by omega,?_⟩
    rw [iterar]
    omega

theorem valores29 :
    iterar 29 864744650=2567996 ∧ peso 29 864744650=13 ∧
    iterar 29 5673589655210=7703990 ∧ peso 29 5673589655210=6 ∧
    iterar 29 288248216=23111972 ∧ peso 29 288248216=16 := by decide +kernel

theorem terna29 {u t : Nat} (a : u=288248217+2^29*t) :
    iterar 29 (3*u-1)+1=2567997+3^14*t ∧
    iterar 29 (3^9*u-1)+1=7703991+3^15*t ∧
    iterar 29 (u-1)+1=23111973+3^16*t := by
  obtain ⟨i,j,k,l,m,n⟩ := valores29
  rw [show 3*u-1=864744650+2^29*(3*t) by omega,
      show 3^9*u-1=5673589655210+2^29*(3^9*t) by omega,
      show u-1=288248216+2^29*t by omega,
      (alzar 29 864744650 _).1,(alzar 29 5673589655210 _).1,
      (alzar 29 288248216 _).1,i,j,k,l,m,n]
  omega

theorem alturas29 {n s d q t : Nat} (hn : 5≤n) (sd : s=9+d)
    (x : iterar 16 n+1=2^s*q) (b : 3^d*q=288248217+2^29*t) :
    ∃ l i r j, 0<l ∧ l<n ∧ 0<r ∧ r<n ∧
      iterar (i+(1+d)+29) l+1=2567997+3^14*t ∧
      iterar (16+s+29) n+1=7703991+3^15*t ∧
      iterar (j+d+29) r+1=23111973+3^16*t := by
  have c : 2≤2^d*q := by
    cases d with
    | zero => simp only [Nat.pow_zero, Nat.one_mul] at b ⊢; omega
    | succ d =>
      have p : 0<q := by
        cases q with
        | zero => rw [Nat.mul_zero] at b; omega
        | succ => omega
      have := Nat.mul_pos (Nat.two_pow_pos d) p
      rw [Nat.pow_succ',Nat.mul_assoc]
      omega
  have e := x
  rw [sd,Nat.pow_add,Nat.mul_assoc] at e
  obtain ⟨l,i,hl,ll,li⟩ := vecinoOcho hn (show 2≤2^(1+d)*q by rw [Nat.pow_add,Nat.mul_assoc]; omega) (by
    rw [Nat.pow_add 2 1 d,Nat.mul_assoc]; omega)
  obtain ⟨r,j,hr,lr,rj⟩ := vecinoNueve c e
  have va := unos li
  have vb := unos x
  have vc := unos rj
  rw [Nat.pow_add,Nat.mul_assoc] at va
  rw [sd,Nat.pow_add,Nat.mul_assoc] at vb
  refine ⟨l,i,r,j,hl,ll,hr,lr,?_⟩
  subst s
  rw [Salidas.sumar _ 29 l,Salidas.sumar _ 29 n,Salidas.sumar _ 29 r,
      Salidas.sumar i,Salidas.sumar 16, Salidas.sumar j,
      show iterar (1+d) (iterar i l)=3*(3^d*q)-1 by omega,
      show iterar (9+d) (iterar 16 n)=3^9*(3^d*q)-1 by omega,
      show iterar d (iterar j r)=3^d*q-1 by omega]
  exact terna29 b

theorem salida29 {n s d q t : Nat} (hn : 5≤n) (sd : s=9+d)
    (x : iterar 16 n+1=2^s*q) (b : 3^d*q=288248217+2^29*t) :
    ∃ m, 0<m ∧ m<n ∧ Identicos n m := by
  obtain ⟨l,i,r,j,hl,ll,hr,lr,li,c,rj⟩ := alturas29 hn sd x b
  obtain ⟨a,z,e,hz⟩ := Cimas.quita (show 0<2567997+3^14*t by omega)
  rcases Cimas.alterna (iterar (i+(1+d)+29) l) (iterar (16+s+29) n) (iterar (j+d+29) r)
      a z (li.trans e) (by omega) (by omega) hz with f|f
  · exact ⟨l,hl,ll,QuinceMenos.encuentro (i:=16+s+29+(a+2)) (j:=i+(1+d)+29+(a+2))
      (by rw [Salidas.sumar _ (a+2),Salidas.sumar _ (a+2) l,f])⟩
  · exact ⟨r,hr,lr,QuinceMenos.encuentro (i:=16+s+29+(a+2)) (j:=j+d+29+(a+2))
      (by rw [Salidas.sumar _ (a+2),Salidas.sumar _ (a+2) r,f])⟩

#print axioms vecinoNueve
#print axioms valores29
#print axioms terna29
#print axioms alturas29
#print axioms salida29
end RamaImpar
