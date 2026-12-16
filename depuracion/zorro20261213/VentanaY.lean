/- Cortes de escala para uno y dos enlaces internos consecutivos. -/
import TablaArcoY
namespace VentanaY
open ArcoY ApoyoOmitido

def num (e : Nat) := 3^(e+3)
def den (e c : Nat) := 2^(e+6+c)
def piso (c : Nat) := 12*4^c
def Bajo (w m : Nat) := m<w/2 ∧ 2*w≤27*m+6
def Enlace (w e c n m : Nat) :=
  Arco e c n m ∧ n<w/2 ∧ Bajo w m ∧ (c=0 ∧ w≤9*n+2 ∨ c=1 ∧ 4*w≤9*n)
def P (n : Nat) := 108*n+32
def Q (n : Nat) := 108*n+27

variable {w m n l e c f d h H : Nat}

theorem necesario (a : Perdido w m (2^(h+1)) H) (b : TechoFuente.maximo h≤H)
    (p : AntecedentesY.Anterior (9*m+2) n) (x : n<w/2) :
    ∃ e c, Enlace w e c n m := by
  obtain ⟨e,c,u,v⟩ := interno a b p x
  exact ⟨e,c,u,x,⟨a.2.1,(limite a).1⟩,v⟩

theorem margen (u : e≤5) (v : c≤1) : 5*den e c < 76*num e := by
  have p : e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 := by omega
  have q : c=0 ∨ c=1 := by omega
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases q with rfl|rfl <;> decide

theorem corte (a : Enlace w e c n m) :
    piso c*w<Q n ∧ 8*w<Q m ∧ P m<54*w ∧
    den e c*Q m=num e*P n ∧ den e c*P m<num e*(54*w) := by
  obtain ⟨g,u,⟨v,b⟩,x⟩ := a
  have y := margen g.1 g.2.1
  have r : den e c*Q m=num e*P n := by
    have t := ecuacion g
    have z : den e c = 4*2^(e+4+c) := by
      unfold den
      rw [show e+6+c=2+(e+4+c) by omega,Nat.pow_add]
    unfold num P Q
    rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_add (3^(e+3)),
        Nat.mul_left_comm (3^(e+3)),Nat.mul_comm (den e c) 27,
        Nat.mul_comm (3^(e+3)) 32]
    unfold den at *
    have j : 3^(e+3)=27*3^e := by rw [Nat.pow_add,Nat.mul_comm]
    omega
  unfold P Q at *
  refine ⟨?_,by omega,by omega,r,?_⟩
  · rcases x with ⟨rfl,_⟩|⟨rfl,_⟩ <;> unfold piso <;> omega
  have z := Nat.mul_le_mul_left (num e) (show 108*n+32+76≤54*w by omega)
  rw [Nat.mul_add (num e) _ 76,Nat.mul_comm (num e) 76] at z
  rw [show 108*m+32=108*m+27+5 by omega,Nat.mul_add _ _ 5,Nat.mul_comm _ 5]
  omega

theorem uno (a : Enlace w e c n m) : piso c*num e < 54*den e c := by
  obtain ⟨k,_,u,r,_⟩ := corte a
  have x : piso c*w<P n := by unfold P Q at *;omega
  have y : Q m<54*w := by unfold P Q at *;omega
  have z := Nat.mul_lt_mul_of_pos_left x (show num e>0 by exact Nat.pow_pos (by decide))
  rw [← r] at z
  have t := Nat.lt_trans z (Nat.mul_lt_mul_of_pos_left y (Nat.two_pow_pos _))
  apply Nat.lt_of_mul_lt_mul_right (a:=w)
  rw [Nat.mul_comm (piso c),Nat.mul_comm 54,Nat.mul_assoc,Nat.mul_assoc (den e c)]
  exact t

def Compatible (e c f d : Nat) :=
  piso c*num e < 54*den e c ∧ piso d*num f < 54*den f d ∧
  piso d*den e c < 54*num e ∧
  piso c*num e*num f < 54*den e c*den f d ∧
  8*den e c*den f d < 54*num e*num f

theorem mover {a b c d : Nat} (g : a<b) (x : c=a) (y : d=b) : c<d := by rwa [x,y]

theorem dos (a : Enlace w e c n m) (b : Enlace w f d m l) : Compatible e c f d := by
  have h : 0<num e := Nat.pow_pos (by decide)
  have j : 0<num f := Nat.pow_pos (by decide)
  have i : 0<den e c := Nat.two_pow_pos _
  have k : 0<den f d := Nat.two_pow_pos _
  obtain ⟨u,_,_,r,s⟩ := corte a
  obtain ⟨v,z,t,y,_⟩ := corte b
  refine ⟨uno a,uno b,?_,?_,?_⟩
  · have x : piso d*w<P m := by unfold P Q at *;omega
    have g := Nat.lt_trans (Nat.mul_lt_mul_of_pos_left x i) s
    apply Nat.lt_of_mul_lt_mul_right (a:=w)
    exact mover g (by ac_rfl) (by ac_rfl)
  · have x : piso c*w<P n := by unfold P Q at *;omega
    have g := Nat.mul_lt_mul_of_pos_left x h
    rw [← r] at g
    have o : Q m<P m := by unfold P Q;omega
    have p := Nat.mul_lt_mul_of_pos_left (Nat.lt_trans g (Nat.mul_lt_mul_of_pos_left o i)) j
    rw [Nat.mul_left_comm (num f) (den e c),← y] at p
    have w1 : Q l<54*w := by unfold P Q at *;omega
    have w2 := Nat.lt_trans p (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left w1 k) i)
    apply Nat.lt_of_mul_lt_mul_right (a:=w)
    exact mover w2 (by ac_rfl) (by ac_rfl)
  have p := Nat.mul_lt_mul_of_pos_left z k
  rw [y] at p
  have w1 := Nat.mul_lt_mul_of_pos_left p i
  rw [Nat.mul_left_comm (den e c) (num f)] at w1
  have w2 := Nat.lt_trans w1 (Nat.mul_lt_mul_of_pos_left s j)
  apply Nat.lt_of_mul_lt_mul_right (a:=w)
  exact mover w2 (by ac_rfl) (by ac_rfl)

end VentanaY
#print axioms VentanaY.necesario
#print axioms VentanaY.corte
#print axioms VentanaY.uno
#print axioms VentanaY.dos
