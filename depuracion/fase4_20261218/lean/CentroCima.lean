import CimaCiclo
import Diadica
import ColaInversa

/- Centro de una banda en la precisión u. Cuando el competidor consume
   más cifras, se para la inversión exactamente tras w+h+u impares. -/
namespace CentroCima
open Salidas Reinicios PrecioLibre BandasLibres

def centro (Z w u h d y : Nat) :=
    banda h Z (iterar d y) ∧ peso d y=w+h+u

theorem distinto {u : Nat} (r : 0<u) (d j : Nat) : 2^d≠2^j*3^u := by
  intro g
  have p:=Nat.one_lt_pow (Nat.ne_of_gt r) (by decide : 1<3)
  have h : 2^j<2^d := by
    rw [g]
    have k:=Nat.mul_lt_mul_of_pos_left p (Nat.pow_pos (n:=j) (by decide : 0<2))
    rw [Nat.mul_one] at k
    exact k
  have hd : j<d := Nat.lt_of_not_ge fun b=>Nat.not_le_of_lt h
    (Nat.pow_le_pow_right (by decide) b)
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt hd)
  rw [hk,Nat.pow_add] at g
  have e:=Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) g
  obtain ⟨t,ht⟩:=Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  have i:=CimaCiclo.impar u
  rw [←e,ht,Nat.pow_succ] at i
  omega

theorem caro {Z w u h d y j x : Nat} (r : 0<u)
    (a : BandasLibres.libre j w u x Z) (c : centro Z w u h d y) :
    2^j*3^u<2^d := by
  apply Nat.lt_of_le_of_ne _ (Ne.symm (distinto r d j))
  apply Nat.le_of_not_gt
  intro g
  have t:=Nat.mul_lt_mul_of_pos_right g (Nat.pow_pos (n:=w+h) (by decide : 0<3))
  rw [Nat.mul_assoc,Nat.mul_comm (3^u),←Nat.pow_add,←c.2] at t
  exact a h _ c.1 ⟨d,y,rfl,Nat.le_of_eq c.2,Nat.le_of_lt t,fun e=>(Nat.ne_of_lt t e).elim⟩

theorem corto {Z w u h d y : Nat} (z : 0<Z) (c : centro Z w u h d y) :
    0<y ∧ 3^w*3^u*y<2^d*(Z+1) := by
  have v:=MinimoCima.encima c.1
  constructor
  · apply Nat.pos_of_ne_zero
    intro e
    rw [e,BandasLibres.cero] at v
    omega
  have b:=Nat.lt_of_le_of_lt (GiroMinimo.piso d y)
    (Nat.mul_lt_mul_of_pos_left (show iterar d y<3^h*(Z+1) by omega)
      (Nat.pow_pos (by decide : 0<2)))
  rw [c.2,show w+h+u=h+(w+u) by omega,Nat.pow_add,Nat.pow_add, Nat.mul_assoc,
      Nat.mul_left_comm (2^d)] at b
  exact Nat.lt_of_mul_lt_mul_left b

theorem retraer {Z w u h d Y q : Nat}
    (b : banda h (Z+3^(w+u)*q) (iterar d Y)) (p : peso d Y=w+h+u) :
    ∃ y, Y=y+2^d*q ∧ centro Z w u h d y := by
  obtain ⟨M,m,t,e⟩:=b
  have r : iterar d Y+M=3^h*(Z+1)+3^peso d Y*q := by
    rw [p,e,show w+h+u=h+(w+u) by omega,Nat.pow_add 3 h,Nat.mul_assoc,
        ←Nat.mul_add, Nat.add_right_comm Z]
  have l:=Nat.le_trans t (Nat.pow_le_pow_left (by decide : 2≤3) h)
  have g:=Nat.mul_le_mul_left (3^h) (show 1≤Z+1 by omega)
  rw [Nat.mul_one] at g
  have k : 2^d*q≤Y := by
    apply Nat.le_of_not_gt
    intro f
    have :=FranjaPalabras.estricta d Y q f
    omega
  obtain ⟨y,hq⟩:=Nat.exists_eq_add_of_le k
  rw [Nat.add_comm] at hq
  subst Y
  rw [(alzar _ _ _).1,(alzar _ _ _).2] at r
  rw [(alzar _ _ _).2] at p
  exact ⟨y,rfl,⟨M,m,t,by omega⟩,p⟩

theorem cortar {Z w u h D Y j x q : Nat}
    (s : BandasLibres.libre j w u x Z)
    (b : banda h (Z+3^(w+u)*q) (iterar D Y))
    (g : precio j (w+h) D (peso D Y) (x+2^j*(3^u*q)) Y) :
    ∃ d y, centro Z w u h d y ∧
      ColaInversa.alcanza D (2^d) (2^j*3^u) (y+2^d*q) := by
  have m : w+h+u≤peso D Y := by
    apply Nat.le_of_not_gt
    intro e
    exact BandasLibres.traslada s q h _ b ⟨D,Y,rfl,by omega,g⟩
  obtain ⟨f,d,r,l⟩:=Diadica.cortar m
  subst D
  rw [sumar] at b
  obtain ⟨y,k,c⟩:=retraer b l
  refine ⟨d,y,c,f,by omega,Y,k,?_⟩
  have a:=g.1
  rw [IntervaloVisita.suma,l,Nat.pow_add 2,Nat.pow_add 3 (peso f Y),
      Nat.pow_add 3 (w+h),Nat.mul_comm (3^(w+h)),←Nat.mul_assoc (3^peso f Y),
      ←Nat.mul_assoc (2^j)] at a
  rw [Nat.mul_comm (2^d),Nat.mul_right_comm (2^j),Nat.mul_assoc (2^j)]
  exact Nat.le_of_mul_le_mul_right a (Nat.pow_pos (by decide))

#print axioms caro
#print axioms corto
#print axioms retraer
#print axioms cortar
end CentroCima
