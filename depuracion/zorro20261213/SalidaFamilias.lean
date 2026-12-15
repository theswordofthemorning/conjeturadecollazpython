/- Regla con cualquier distancia y reloj. Reducción al resto pendiente
   en el sentido de IgualdadIdentitaria. -/
import SalidaOcho
namespace RamaImpar
open Salidas Reinicios IgualdadIdentitaria
set_option maxHeartbeats 2500000
attribute [local irreducible] iterar peso T

def Reune (h k r : Nat) : Prop :=
  iterar h r=iterar h (3^k*(r+1)-1) ∧
  peso h r=k+peso h (3^k*(r+1)-1)

theorem trasladar {h k r : Nat} (a : Reune h k r) (t : Nat) :
    iterar h (r+2^h*t)=iterar h (3^k*(r+2^h*t+1)-1) := by
  have pos := Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=k)) (show 0<r+1 by omega)
  have e : 3^k*(r+2^h*t+1)-1=3^k*(r+1)-1+2^h*(3^k*t) := by
    rw [show r+2^h*t+1=r+1+2^h*t by omega,Nat.mul_add,
        show 3^k*(2^h*t)=2^h*(3^k*t) by ac_rfl]
    omega
  rw [e,(alzar h r t).1,(alzar h _ (3^k*t)).1,a.1,a.2,Nat.pow_add]
  ac_rfl

theorem reunion {n m j h k d q r t : Nat}
    (a : iterar 16 n+1=2^(k+d)*q) (b : iterar j m+1=2^d*q)
    (u : 3^d*q=r+2^h*t+1) (v : Reune h k r) :
    iterar (16+(k+d)+h) n=iterar (j+d+h) m := by
  have c := unos a
  have e := unos b
  rw [Nat.pow_add,Nat.mul_assoc,u] at c
  rw [u] at e
  rw [Salidas.sumar _ h,Salidas.sumar 16,Salidas.sumar _ h m,Salidas.sumar j,
      show iterar (k+d) (iterar 16 n)=3^k*(r+2^h*t+1)-1 by omega,
      show iterar d (iterar j m)=r+2^h*t by omega]
  exact (trasladar v t).symm

def Gana (n : Nat) : Prop :=
  ∃ k d q r t m j, 1≤k ∧ k≤8 ∧ q%2=1 ∧ r<2^21 ∧
    0<m ∧ m<n ∧ iterar 16 n+1=2^(k+d)*q ∧ iterar j m+1=2^d*q ∧
    3^d*q=r+2^21*t+1 ∧ Reune 21 k r

theorem ganaMenor {n : Nat} (a : Gana n) :
    ∃ m, 1≤m ∧ m<n ∧ Identicos n m := by
  obtain ⟨k,d,q,r,t,m,j,_,_,_,_,p,l,x,y,u,v⟩ := a
  exact ⟨m,p,l,QuinceMenos.encuentro (reunion x y u v)⟩

theorem reduccion :
    Collatz ↔ ∀ n, 2≤n → n%MF ∈ QuinceMenos.pendientes → ¬ Gana n →
      ∃ m, 1≤m ∧ m<n ∧ Identicos n m := by
  rw [QuinceMenos.reduccion]
  constructor
  · exact fun v n hn hp _ => v n hn hp
  · intro v n hn hp
    by_cases g : Gana n
    · exact ganaMenor g
    · exact v n hn hp g

theorem gemelos {w : Nat} (a : w%4=3) :
    iterar 2 (w-1)=iterar 2 (3*w-1) ∧
    peso 2 (w-1)=1+peso 2 (3*w-1) := by
  simp only [iterar,peso,T]
  split <;> split <;> split <;> split <;> constructor <;> omega

theorem dosRestos {r : Nat} (h : r=2079340 ∨ r=2091214) : Reune 21 8 r := by
  rcases h with rfl|rfl <;> unfold Reune <;> decide +kernel

theorem ganaOcho {n d q r t : Nat} (hn : 5≤n)
    (a : iterar 16 n+1=2^(8+d)*q) (b : 3^d*q=r+2^21*t+1)
    (h : r=2079340 ∨ r=2091214) : Gana n := by
  have par : q%2=1 := by
    by_cases e : q%2=0
    · obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero e
      rw [hu,show 3^d*(2*u)=2*(3^d*u) by ac_rfl] at b
      omega
    · omega
  have z : 2≤2^d*q := by
    cases d with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at b ⊢; omega
    | succ i =>
      rw [Nat.pow_succ',Nat.mul_assoc]
      have : 0<2^i*q := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
      omega
  have c := a
  rw [Nat.pow_add,Nat.mul_assoc] at c
  obtain ⟨m,j,p,l,e⟩ := vecinoOcho hn z c
  exact ⟨8,d,q,r,t,m,j,by decide,by decide,par,by omega,p,l,a,e,b,dosRestos h⟩

#print axioms dosRestos
#print axioms ganaOcho
#print axioms trasladar
#print axioms reunion
#print axioms ganaMenor
#print axioms reduccion
#print axioms gemelos
end RamaImpar
