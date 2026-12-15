/- Tritonas. Reducción de un testigo directo a partir de su prefijo. -/
import IntermedioPeso
namespace Tritonas.Pesos
open TresMarcas.Ultimo TresMarcas.Ultimo.Potencias Salidas Reinicios

def Recorte (l z y q : Nat) :=
  0<l ∧ 0<y ∧ 3 ∣ y+1 ∧ iterar l (3*z+2)=y ∧ peso l (3*z+2)=q ∧
    ((iterar l z=3*y+2 ∧ peso l z=q+2) ∨
     (iterar l z=9*y+8 ∧ peso l z=q+3 ∧ y%4=0))

theorem coincide {l z y q j : Nat} (h : Recorte l z y q) (lj : 2≤j) :
    iterar j (3*y+2)=iterar (l+j) z ∧ peso j (3*y+2)+q+2=peso (l+j) z := by
  rw [sumar,sumaPeso]
  rcases h.2.2.2.2.2 with ⟨a,b⟩|⟨a,b,e⟩
  · rw [a,b]; omega
  rw [a,b]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le lj
  obtain ⟨x,p⟩ := multiplo (y/4)
  rw [show 4*(y/4)=y by omega] at x p
  rw [sumar,sumar,sumaPeso,sumaPeso,x]
  omega

theorem acorta {k z y l j g d q : Nat} (p : Directo k z (l+j) (g+q+1) d)
    (h : Recorte l z y q) (lt : l<g+q) (lj : 2≤j) :
    Cruzado k y j g d := by
  obtain ⟨a,b⟩ := coincide h lj
  obtain ⟨hl,hy,dy,v,m,_⟩ := h
  obtain ⟨⟨⟨_,_,plazo,s⟩,t⟩,u⟩ := p
  have pos := Nat.pow_pos (by decide : 0<3) (n:=k+1)
  rcases s with ⟨_,r,i,jj⟩|s
  · rcases t with ⟨_,w,f,e,c,pw⟩|t
    · have limite (i x : Nat) : peso i x≤i := by
        induction i generalizing x with
        | zero => exact Nat.le_refl _
        | succ i ih => rw [peso]; have := ih (T x); omega
      have := limite (w+1) (3*z+2)
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show l≤w by omega)
      rw [sumar,v] at c r
      rw [Nat.add_assoc,sumaPeso,v,m] at pw
      rw [sumaPeso,v,m] at jj
      exact ⟨⟨⟨hy,dy,Or.inl (by omega),Or.inr ⟨by omega,r,by omega,by omega⟩⟩,
        Or.inr ⟨by omega,n,by omega,by omega,c,by omega⟩⟩,by omega⟩
    omega
  omega

theorem ampliaRecorte {l z y q : Nat} (h : Recorte l z y q) (n : Nat)
    (c : iterar l z=9*y+8 → 4 ∣ n) :
    Recorte l (z+2^l*(3*n)) (y+3^q*(9*n)) q := by
  obtain ⟨hl,hy,dy,v,m,o⟩ := h
  have u := alzar l z (3*n)
  have w := alzar l (3*z+2) (9*n)
  rw [v,m,show 3*z+2+2^l*(9*n)=3*(z+2^l*(3*n))+2 by grind] at w
  refine ⟨hl,by omega,?_,w.1,w.2,?_⟩
  · rw [←Nat.mul_assoc, Nat.mul_assoc _ 9]
    have e : 3^q*(9*n)=3*(3^q*(3*n)) := by grind
    rw [e]; omega
  rcases o with ⟨a,b⟩|⟨a,b,d⟩
  · left
    rw [a,b,Nat.pow_add] at u
    exact ⟨by rw [u.1]; grind,u.2⟩
  right
  rw [a,b,Nat.pow_add] at u
  obtain ⟨s,hs⟩ := c a
  have r : 4 ∣ 3^q*(9*n) := ⟨3^q*(9*s),by rw [hs]; grind⟩
  exact ⟨by rw [u.1]; grind,u.2,by omega⟩

#print axioms acorta
#print axioms ampliaRecorte

structure Ruta where
  l : Nat
  z : Nat
  q : Nat
  m : Nat

def Ruta.y (a : Ruta) := iterar a.l (3*a.z+2)

def validaRuta (a : Ruta) : Bool :=
  decide (0<a.l ∧ a.l≤13 ∧ 1≤a.q ∧ 0<a.y ∧ 3 ∣ a.y+1 ∧ peso a.l (3*a.z+2)=a.q ∧
    ((iterar a.l a.z=3*a.y+2 ∧ peso a.l a.z=a.q+2) ∨
      (iterar a.l a.z=9*a.y+8 ∧ peso a.l a.z=a.q+3 ∧ a.y%4=0)) ∧
    (iterar a.l a.z=9*a.y+8 → 4 ∣ a.m))

theorem porRuta {a : Ruta} (v : validaRuta a=true) {k j g d : Nat} (n : Nat)
    (hg : 36≤g) (gt : g≤38)
    (p : Directo k (a.z+2^a.l*(3*(a.m*n))) j g d) :
    ∃ y, Cruzado k y (j-a.l) (g-(a.q+1)) d ∧ g-(a.q+1)≤36 ∧ j-a.l<j := by
  simp only [validaRuta,decide_eq_true_eq] at v
  obtain ⟨l,ll,u,hy,dy,m,o,r⟩ := v
  have c : Recorte a.l a.z a.y a.q := ⟨l,hy,dy,rfl,m,o⟩
  have b := ampliaRecorte c (a.m*n) (fun e => Nat.dvd_mul_right_of_dvd (r e) _)
  have limite (i x : Nat) : peso i x≤i := by
    induction i generalizing x with
    | zero => exact Nat.le_refl _
    | succ i ih => rw [peso]; have := ih (T x); omega
  have q := limite a.l (3*a.z+2)
  have f := limite j (a.z+2^a.l*(3*(a.m*n)))
  have pos := Nat.pow_pos (by decide : 0<3) (n:=k+1)
  have z : g≤j := by rcases p.1.1.2.2.2 with s|s <;> have := p.2 <;> omega
  have t : Directo k (a.z+2^a.l*(3*(a.m*n))) (a.l+(j-a.l)) (g-(a.q+1)+a.q+1) d := by
    rwa [show a.l+(j-a.l)=j by omega,show g-(a.q+1)+a.q+1=g by omega]
  exact ⟨_,acorta t b (by omega) (by omega),by omega,by omega⟩

#print axioms porRuta
end Tritonas.Pesos
