/- En el último par de pasos se intercambian PI y PP según el lado.
   Cualquier visita al final viene de uno de los dos sitios. -/
import ExtremoRacha
import CincoExtremos
namespace RamaImpar.Extremos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 6000000
attribute [local irreducible] iterar peso T

def Forzada (n m H : Nat) : Prop :=
  0<m ∧ m<n ∧ Directa n H ∧
  (∀ i, i<H → ¬Directa n i) ∧
  Alcanza H (peso H n+2) (iterar H n) m (H+3) ∧
  ∀ z j, 0<z → z<n → Alcanza H (peso H n+2) (iterar H n) z j → z=m ∧ j=H+3

theorem doble {z j h p q : Nat} (b : 9*2^(h+1)<3^p) (r : (4*q+2)%3=2)
    (a : Alcanza (h+2) (p+1) (3*q+2) z j) :
    ∃ i, j=i+2 ∧ (Alcanza h p (4*q+2) z i ∨ Alcanza h (p+1) (12*q+8) z i) := by
  have c : 9*2^(h+1+1)<3^(p+1) := by rw [Nat.pow_succ 2 (h+1),Nat.pow_succ 3 p]; omega
  obtain ⟨i,u,v⟩ := Tardia.dosEntradas a c (by omega : 2*(3*q+2)=3*(2*q+1)+1)
  rcases v with v|v
  · obtain ⟨k,d,g⟩ := Tardia.soloPar v b (by omega)
    rw [show 2*(2*q+1)=4*q+2 by omega] at g
    exact ⟨k,by omega,Or.inl g⟩
  · have f : 9*2^(h+1)<3^(p+1) := by rw [Nat.pow_succ]; omega
    obtain ⟨k,d,g⟩ := Tardia.soloPar v f (by omega)
    rw [show 2*(2*(3*q+2))=12*q+8 by omega] at g
    exact ⟨k,by omega,Or.inr g⟩

theorem finalDos {x y w p : Nat} (o : empareja x y w p) (d : min x y%4=2) :
    x%2=0 ∧ iterar 2 x=iterar 2 y ∧ w+peso 2 x=p+peso 2 y ∧
    ∀ z j h, 9*2^(h+1)<3^min w p → Alcanza (h+2) (w+peso 2 x) (iterar 2 x) z j →
      ∃ i, j=i+2 ∧ (Alcanza h w x z i ∨ Alcanza h p y z i) := by
  obtain ⟨r,s,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := o
  · have u : x=4*(x/4)+2 := by omega
    have v : 3*x+2=12*(x/4)+8 := by omega
    obtain ⟨e,f⟩ := Tardia.parImpar _ _ u
    obtain ⟨g,k⟩ := Tardia.dosPares _ _ v
    refine ⟨by omega,by omega,by omega,?_⟩
    intro z j h b a
    rw [Nat.min_eq_left (by omega : w≤w+1)] at b
    rw [e,f] at a
    obtain ⟨i,l,c⟩ := doble b (by omega) a
    rw [←u,←v] at c
    exact ⟨i,l,c⟩
  · have u : y=4*(y/4)+2 := by omega
    have v : 3*y+2=12*(y/4)+8 := by omega
    obtain ⟨e,f⟩ := Tardia.parImpar _ _ u
    obtain ⟨g,k⟩ := Tardia.dosPares _ _ v
    refine ⟨by omega,by omega,by omega,?_⟩
    intro z j h b a
    rw [Nat.min_eq_right (by omega : p≤p+1)] at b
    rw [g,k,Nat.add_zero] at a
    obtain ⟨i,l,c⟩ := doble b (by omega) a
    rw [←u,←v] at c
    exact ⟨i,l,c.symm⟩

theorem primera {n m h : Nat} (p : 0<m) (l : m<n)
    (o : empareja (iterar h n) (iterar (h+3) m) (peso h n+2) (peso (h+3) m))
    (d : min (iterar h n) (iterar (h+3) m)%4=2)
    (b : 9*2^(h+1)<3^min (peso h n+2) (peso (h+3) m))
    (a : ¬Directa n h) (s : Solo n m h) : Forzada n m (h+2) := by
  obtain ⟨e,f,g,k⟩ := finalDos o d
  have t : Alcanza (h+2) (peso (h+2) n+2) (iterar (h+2) n) m (h+2+3) := by
    unfold Alcanza
    rw [show h+2+3=h+3+2 by omega,Salidas.sumar,sumaPesos,Salidas.sumar h 2 n,
        sumaPesos h 2 n,show peso h n+peso 2 (iterar h n)+2=peso (h+3) m+peso 2 (iterar (h+3) m) by omega,
        Nat.sub_self,Nat.pow_zero,Nat.mul_one,show h+3+2=h+2+3 by omega,Nat.pow_add 2 (h+2) 3]
    exact ⟨f.symm,Nat.le_refl _,by omega⟩
  refine ⟨p,l,daDirecta ⟨m,_,p,l,t⟩,?_,t,?_⟩
  · intro i u c
    have v := prolonga c (show i≤h+1 by omega)
    obtain ⟨z,j,r,q,y⟩ := (directaListo (by omega : 0<n) _).mp v
    rw [(ultimo h n).1,(ultimo h n).2,e,Nat.add_zero,T,if_pos e] at y
    have b1 := Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (n:=3) (by decide)
      (Nat.min_le_left (peso h n+2) (peso (h+3) m)))
    obtain ⟨j,_,y⟩ := Tardia.soloPar y b1 (by have := o.1; omega)
    rw [show 2*(iterar h n/2)=iterar h n by omega] at y
    exact a (daDirecta ⟨z,j,r,q,y⟩)
  · intro z j r q y
    rw [Salidas.sumar,sumaPesos,show peso h n+peso 2 (iterar h n)+2=peso h n+2+peso 2 (iterar h n) by omega] at y
    obtain ⟨i,u,c|c⟩ := k z j h b y
    · exact False.elim (a (daDirecta ⟨z,i,r,q,c⟩))
    · have := s z i q c
      omega

#print axioms primera
end RamaImpar.Extremos
