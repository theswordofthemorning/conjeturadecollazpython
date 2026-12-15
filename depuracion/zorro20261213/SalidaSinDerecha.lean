/- Cuando están excluidos el centro y el lado derecho, la salida PI
   tampoco aporta una visita. En PP basta el lado izquierdo. -/
import SinDosRacha
import BaseSalidaPIP
import TresPasosMas
namespace RamaImpar.PIP
open Salidas Reinicios AlturaVecinas Tardia
set_option maxHeartbeats 5500000
set_option maxRecDepth 20000
attribute [local irreducible] iterar peso T

theorem excluyeDos {b k t a : Nat} (f : ladoSolo (b,k)=true)
    (d : 2^a∣iterar 20 (b+9*2^20*t)+1) :
    SinDos (b+9*2^20*t) (20+a) := by
  simp only [ladoSolo,Bool.and_eq_true,decide_eq_true_eq] at f
  obtain ⟨⟨⟨_,_,_,_,w,r,_⟩,c⟩,u⟩ := f
  apply todaProgresion (by rw [w]; decide) r _ d
  intro i
  apply sinPorCierre
  rw [(alzarNueve _ _ _).1,(alzarNueve _ _ _).2]
  constructor
  · intro m j v
    exact (leer c v).2
  · intro m j v
    have eq (x p : Nat) : 3*(x+3^p*i)+2=3*x+2+3^(p+1)*i := by
      rw [Nat.pow_succ',Nat.mul_assoc 3,Nat.mul_add]
      omega
    rw [eq] at v
    exact (leer u v).1 rfl

theorem parPrevio {n h p y : Nat} (e : SinDos n h)
    (x : iterar h n=y) (w : peso h n+2=p)
    (l : 9*2^(h+1)<3^p) (b : y%3=2) (par : y%2=0) :
    ¬Directa n (h+1) := by
  intro v
  obtain ⟨m,j,mp,mn,u⟩ := (directaListo (show 0<n by
    obtain ⟨_,_,q,_⟩ := directaOrigen v
    omega) _).mp v
  rw [(ultimo h n).1,(ultimo h n).2,x,par,Nat.add_zero,w,T,if_pos par] at u
  obtain ⟨i,_,z⟩ := soloPar u l (by omega)
  rw [show 2*(y/2)=iterar h n by omega,←w] at z
  exact e.1 ⟨m,i,mp,mn,z⟩

theorem faltaPI {n h q : Nat} (p : 0<n) (e : SinDos n h)
    (x : iterar h n=4*q+2) (l : 9*2^(h+1)<3^(peso h n+2))
    (a : iterar h n%3=2) : ¬Directa n (h+2) := by
  have no := parPrevio e x rfl l (by omega) (by omega)
  have v := parImpar _ _ x
  intro u
  obtain ⟨m,j,mp,mn,z⟩ := (directaListo p _).mp u
  rw [Salidas.sumar,sumaPesos,v.1,v.2,show peso h n+1+2=peso h n+2+1 by omega] at z
  have r : 9*2^(h+1+1)<3^(peso h n+2+1) := by
    rw [Nat.pow_succ 2 (h+1),Nat.pow_succ 3 (peso h n+2)]
    omega
  obtain ⟨i,_,g⟩ := dosEntradas z r (by omega : 2*(3*q+2)=3*(2*q+1)+1)
  rcases g with g|g
  · apply no
    apply daDirecta
    rw [(ultimo h n).1,(ultimo h n).2,x,T,if_pos (by omega : (4*q+2)%2=0),
        show (4*q+2)/2=2*q+1 by omega,show (4*q+2)%2=0 by omega,Nat.add_zero]
    exact ⟨m,i,mp,mn,g⟩
  · have k : 9*2^(h+1)<3^(peso h n+2+1) := by rw [Nat.pow_succ]; omega
    obtain ⟨j',_,w⟩ := soloPar g k (by omega)
    rw [show 2*(2*(3*q+2))=3*iterar h n+2 by omega] at w
    exact e.2 ⟨m,j',mp,mn,w⟩

theorem datos {b k : Nat} (f : ladoSolo (b,k)=true) (t : Nat) :
    let n := b+9*2^20*t
    0<n ∧ peso 20 n=13 ∧ iterar 20 n%3=2 ∧ 3≤iterar 20 n ∧ 9*(iterar 20 n+1)≤16*n := by
  simp only [ladoSolo,Bool.and_eq_true,decide_eq_true_eq] at f
  obtain ⟨⟨⟨p,_,_,_,w,_,x,a,l⟩,_⟩,_⟩ := f
  dsimp only
  rw [(alzarNueve _ _ _).1,(alzarNueve _ _ _).2,w]
  omega

theorem plazoPI {b k t s q : Nat} (f : ladoSolo (b,k)=true)
    (d : 2^(1+s)∣iterar 20 (b+9*2^20*t)+1)
    (x : iterar (21+s) (b+9*2^20*t)=4*q+2) :
    ¬Directa (b+9*2^20*t) (23+s) := by
  obtain ⟨p,w,_,_,_⟩ := datos f t
  have e := excluyeDos f d
  rw [←Nat.add_assoc] at e
  rw [show 23+s=21+s+2 by omega]
  refine faltaPI p e x ?_ ?_
  · rw [show 21+s=20+(1+s) by omega,sumaPesos,w,pesoUnos d,
        show 13+(1+s)+2=16+s by omega]
    rw [←Nat.add_assoc 20 1 s]
    exact coste s
  · obtain ⟨u,l⟩ := d
    have v := unos l
    rw [←Salidas.sumar,←Nat.add_assoc,Nat.pow_add 3 1 s,Nat.mul_assoc (3^1) (3^s) u] at v
    rw [show 20+1=21 by rfl] at v
    omega

#print axioms excluyeDos
#print axioms faltaPI
#print axioms plazoPI
end RamaImpar.PIP
