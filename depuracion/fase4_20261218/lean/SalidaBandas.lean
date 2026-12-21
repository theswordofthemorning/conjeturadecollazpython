import DosBits

/- La ausencia en sólo dos filas basta para recuperar TODAS las
   bandas tras la salida. Se usa el cambio de índices de Codex B. -/
namespace SalidaBandas
open Salidas Reinicios PrecioLibre BandasLibres UnSigno

def lado (j w u x Z a : Nat) : Prop :=
  pase j w u x Z ∨
  (a=0 ∧ pase j (w-1) u x (izquierda Z)) ∨
  (a=1 ∧ pase j (w+1) u x (derecha Z))

theorem toca {Z U a n v k j w u x : Nat} (z : Z+1=3^(n+2)*v)
    (g : U+1=3^(n+k)*(3*v)) (d : U%2=0)
    (e : k+peso 2 U=1+a) (l : a≤1)
    (t : pase j (w+n+k) u x U) : lado j (w+n+1) u x Z a := by
  have b : peso 2 U=T U%2 := by simp [peso,d]
  by_cases q : k=1
  · left
    rw [show n+2=n+1+1 by omega,Nat.pow_succ,Nat.mul_assoc] at z
    subst k
    rw [show U=Z by omega] at t
    exact t
  right
  by_cases i : k=0
  · left
    refine ⟨by omega,?_⟩
    subst k
    rw [show n+2=n+1+1 by omega,@Nat.pow_succ' 3 (n+1),Nat.mul_assoc,
        Nat.pow_succ,Nat.mul_assoc] at z
    change U+1=3^n*(3*v) at g
    rw [←g] at z
    rw [show U=izquierda Z by unfold izquierda; omega] at t
    exact t
  right
  refine ⟨by omega,?_⟩
  have s : k=2 := by omega
  subst k
  have a0 : Z%3=2 := by
    rw [show n+2=n+1+1 by omega,@Nat.pow_succ' 3 (n+1),Nat.mul_assoc] at z
    omega
  rw [Nat.mul_left_comm,←z] at g
  rw [show U=derecha Z by unfold derecha; omega] at t
  exact t

structure Datos (j w n u c s : Nat) : Prop where
  alto : 2^j≤3^w
  digitos : 3^u<2^(u+c+1)
  pares : j+c≤w+s
  largo : 2^(n+s)≤3^n
  tres : 3≤n

theorem margen {j w n u c s : Nat} (r : Datos j w n u c s) :
    2^(j+n)<3^(w+n-1) := by
  have f : 2^n<3^(n-1) := by
    obtain ⟨k,e⟩:=Nat.exists_eq_add_of_le r.tres
    rw [e, show 3+k-1=2+k by omega, Nat.pow_add, Nat.pow_add]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (by decide : 2^3<(3:Nat)^2) (Nat.pow_pos (by decide)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) k))
  have :=r.tres
  rw [Nat.pow_add,show w+n-1=w+(n-1) by omega,Nat.pow_add]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ r.alto)
    (Nat.mul_lt_mul_of_pos_left f (Nat.pow_pos (by decide)))

theorem origen {Z a n j w u c s x h V : Nat} (r : Datos j w n u c s)
    (z : 3^(n+2)∣Z+1) (p : Z%2=0) (i : T Z%2=a)
    (b : banda h (iterar 2 Z) V)
    (t : pase (j+n+2) (w+n+1+a+h) u x V) :
    h=0 ∧ lado (j+n) (w+n+1) u x Z a := by
  obtain ⟨v,g⟩:=z
  obtain ⟨d,y,l,e,f⟩:=t
  have t0:=r.tres
  have q : 2<d := by
    apply FinDeRacha.minimo (J:=j+n) (V:=w+n+1+a+h-2)
      (n:=2) (y:=y) (x:=x)
    · exact Nat.lt_of_lt_of_le (margen r)
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.sub_add_cancel (by omega)]
    exact f
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2≤d)
  rw [Nat.add_comm 2 d,sumar] at l
  rw [Nat.add_comm 2 d,IntervaloVisita.suma] at e f
  subst V
  obtain ⟨k,hk,b0,b1,t⟩:=DosBits.errores (DosBits.forma p i g) b
  have u0 : pase (j+n) (w+n+k) u x (iterar d y) := by
    rw [show w+n+1+a+h=w+n+k+peso 2 (iterar d y) by omega] at f
    exact ⟨d,y,rfl,by omega,precio_mas.mp f⟩
  by_cases a0 : iterar d y+1=3^(n+k)*(3*v)
  · obtain ⟨r0,r1⟩:=t a0
    exact ⟨r0,toca g a0 r1 (by omega) (by omega) u0⟩
  obtain ⟨D,hD⟩:=Nat.exists_eq_add_of_le (by omega : 3^(n+k)*(3*v)≤iterar d y)
  rw [hD] at u0
  exact False.elim (FrentePositivo.evita r.alto r.digitos r.pares r.largo
    (by omega) (by omega : D<3^k) u0)

theorem salida {Z a n j w u c s x : Nat} (r : Datos j w n u c s)
    (z : 3^(n+2)∣Z+1) (p : Z%2=0) (i : T Z%2=a)
    (h : ¬lado (j+n) (w+n+1) u x Z a) :
    libre (j+n+2) (w+n+1+a) u x (iterar 2 Z) := by
  intro k V b t
  exact h (origen r z p i b t).2

#print axioms margen
#print axioms origen
#print axioms salida

theorem consume {Z a j W u x : Nat} (d : 0<W) (m : Z%3=2) (p : Z%2=0)
    (i : T Z%2=a) (l : lado j W u x Z a) :
    pase (j+2) (W+a) u x (iterar 2 Z) := by
  obtain ⟨e,f,b,c,q⟩:=desde_dos Z m
  rw [p, Nat.add_zero] at q
  have t:=desde_uno (T Z) q
  rw [i] at t
  rcases l with h|⟨rfl,h⟩|⟨rfl,h⟩
  · have :=PrecioLibre.sigue h 2
    rwa [show peso 2 Z=a by simp [peso,p,i]] at this
  · have r:=FinDeRacha.avanza (FinDeRacha.avanza h)
    rw [b,p,e,show izquierda (T Z)%2=1 by unfold izquierda; omega,
        show W-1+0+1=W+0 by omega] at r
    change T (izquierda (T Z))=T (T Z) at t
    rw [t] at r
    exact r
  have r:=FinDeRacha.avanza (FinDeRacha.avanza h)
  rw [c,p,f,show derecha (T Z)%2=0 by unfold derecha; omega] at r
  change T (derecha (T Z))=T (T Z) at t
  rw [t] at r
  exact r

theorem exacta {Z a n j w u c s x : Nat} (r : Datos j w n u c s)
    (z : 3^(n+2)∣Z+1) (p : Z%2=0) (i : T Z%2=a) :
    libre (j+n+2) (w+n+1+a) u x (iterar 2 Z) ↔
      ¬lado (j+n) (w+n+1) u x Z a := by
  refine ⟨?_,salida r z p i⟩
  intro h t
  have m : Z%3=2 := by
    obtain ⟨v,g⟩:=z
    rw [@Nat.pow_succ' 3 (n+1),Nat.mul_assoc] at g
    omega
  exact h 0 _ ⟨1,by decide,by decide,by simp⟩ (consume (a:=a) (W:=w+n+1) (by omega) m p i t)

theorem dos_escapes {Z j w u x : Nat} (t : ¬FinDeRacha.cierre j w u x Z) :
    ∃ a<2, ¬lado j w u x Z a := by
  unfold FinDeRacha.cierre at t
  by_cases l : pase j (w-1) u x (izquierda Z)
  · refine ⟨1,by decide,?_⟩
    rintro (d|⟨a,_⟩|⟨_,r⟩)
    · exact t (Or.inl d)
    · omega
    exact t (Or.inr ⟨l,r⟩)
  refine ⟨0,by decide,?_⟩
  rintro (d|⟨_,r⟩|⟨a,_⟩)
  · exact t (Or.inl d)
  · exact l r
  omega

set_option exponentiation.threshold 2048
theorem alcanza {J W u n : Nat} (h : (J=389 ∧ 246≤W) ∨ (J=390 ∧ 247≤W))
    (l : 262≤n) (t : u≤16) : Datos (J+2) (W+1) n u 9 153 := by
  refine ⟨?_,dieciseis t,by omega,?_,by omega⟩
  · rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact Nat.le_trans (by decide +kernel : 2^(389+2)≤(3:Nat)^(246+1))
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact Nat.le_trans (by decide +kernel : 2^(390+2)≤(3:Nat)^(247+1))
        (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le l
  rw [Nat.add_right_comm 262 m 153,Nat.pow_add 2 (262+153) m,Nat.pow_add 3 262 m]
  exact Nat.mul_le_mul (by decide +kernel : 2^(262+153)≤(3:Nat)^262)
    (Nat.pow_le_pow_left (by decide : 2≤3) m)

#print axioms consume
#print axioms exacta
#print axioms dos_escapes
#print axioms alcanza
end SalidaBandas
