import CodexBMinimo

/- Codex B. Recorte de una visita nueva después de los 14 tritos de t. -/
namespace CodexBCorteAlto
open Salidas Reinicios PrecioLibre BandasLibres CodexBMinimo

theorem toma {d z r : Nat} (p : 0<r) (a : r≤peso d z) :
    ∃ i k, i+k=d ∧ iterar i z%2=1 ∧ peso k (iterar i z)=r := by
  induction d generalizing z with
  | zero => simp [peso] at a; omega
  | succ d ih =>
    rw [peso] at a
    by_cases b : r≤peso d (T z)
    · obtain ⟨i,k,e,v,w⟩:=ih b
      exact ⟨i+1,k,by omega,v,w⟩
    exact ⟨0,d+1,by omega,by simp [iterar]; omega,by rw [iterar,peso]; omega⟩

theorem ordenSufijo {d i k a b z : Nat} (e : i+k=d) (f : a+b=d) (t : b≤k) :
    peso b (iterar a z)≤peso k (iterar i z) := by
  obtain ⟨l,r⟩:=Nat.exists_eq_add_of_le t
  rw [show k=l+b by omega,IntervaloVisita.suma,←sumar,show i+l=a by omega]
  omega

theorem reloj {J v u x V d y : Nat} (m : minimo J v u x V d y)
    (g : 2^J<3^v) (w : v+17≤peso d y) : J+27≤d := by
  have a:=(arranque m g).2.2
  apply Nat.le_of_not_gt
  intro b
  have uno:=Nat.mul_le_mul_left (2^J) (Nat.pow_le_pow_right (by decide : 0<3) w)
  have dos:=Nat.mul_le_mul_right (3^v)
    (Nat.pow_le_pow_right (by decide : 0<2) (show d≤J+26 by omega))
  rw [Nat.pow_add,←Nat.mul_assoc (2^J) (3^v)] at uno
  rw [Nat.pow_add,Nat.mul_right_comm (2^J)] at dos
  have pos:=Nat.mul_pos (Nat.two_pow_pos J) (Nat.pow_pos (n:=v) (by decide : 0<3))
  omega

theorem alto {J v u x V d y i : Nat} (m : minimo J v u x V d y)
    (h : 0<i) (e : i+(J+18)=d) : peso (J+18) (iterar i y)≤v+11 := by
  have a:=recorta m h e
  apply Nat.le_of_not_gt
  intro b
  have t:=Nat.mul_le_mul_left (2^J)
    (Nat.pow_le_pow_right (by decide : 0<3)
      (show v+12≤peso (J+18) (iterar i y) by omega))
  rw [Nat.pow_add,←Nat.mul_assoc (2^J) (3^v)] at t
  rw [Nat.pow_add,Nat.mul_right_comm (2^J)] at a
  have pos:=Nat.mul_pos (Nat.two_pow_pos J) (Nat.pow_pos (n:=v) (by decide : 0<3))
  omega

def tramo (J v d y : Nat) : Prop :=
  (∃ i q, 0<i ∧ i+(J+18)=d ∧ 2≤q ∧ q≤11 ∧ peso (J+18) (iterar i y)=v+q) ∨
  (∃ i k, 0<i ∧ i+k=d ∧ J+19≤k ∧ iterar i y%2=1 ∧ peso k (iterar i y)=v+2)

theorem cortar {J v u x V d y : Nat} (m : minimo J v u x V d y)
    (g : 2^J<3^v) (w : v+17≤peso d y) : tramo J v d y := by
  have l:=reloj m g w
  obtain ⟨i,e⟩:=Nat.exists_eq_add_of_le (show J+18≤d by omega)
  have b : i+(J+18)=d:=by omega
  by_cases t : v+2≤peso (J+18) (iterar i y)
  · have a:=alto m (by omega : 0<i) b
    exact Or.inl ⟨i,peso (J+18) (iterar i y)-v,by omega,b,by omega,by omega,by omega⟩
  obtain ⟨a,k,r,h,o⟩:=toma (show 0<v+2 by omega) (show v+2≤peso d y by omega)
  have ap : 0<a := by
    by_cases z : a=0
    · rw [z,show k=d by omega,iterar] at o
      omega
    omega
  have kp : J+19≤k := by
    by_cases s : k≤J+18
    · have :=ordenSufijo (z:=y) b r s
      omega
    omega
  exact Or.inr ⟨a,k,ap,r,kp,h,o⟩

theorem nueva {J W u x Z : Nat} (s : libre J W 16 x Z)
    (g : 2^J<3^W) (f : ¬libre J W u x Z) :
    ∃ h V d y, banda h Z V ∧ minimo J (W+h) u x V d y ∧
      W+h+17≤peso d y ∧ tramo J (W+h) d y := by
  apply Classical.byContradiction
  intro no
  apply f
  intro h V l p
  obtain ⟨d,y,m⟩:=elegir p
  have w : W+h+17≤peso d y := by
    apply Nat.le_of_not_gt
    intro r
    exact s h V l ⟨d,y,m.vale.1,by omega,m.vale.2.2⟩
  have a:=Nat.lt_of_lt_of_le g
    (Nat.pow_le_pow_right (by decide : 0<3) (show W≤W+h by omega))
  exact no ⟨h,V,d,y,l,m,w,cortar m a w⟩

#print axioms toma
#print axioms reloj
#print axioms alto
#print axioms cortar
#print axioms nueva
end CodexBCorteAlto
