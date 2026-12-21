import CodexBReflejo

/- Codex B. Criterio exacto del pase a m unos, para las cinco
   columnas a módulo 9. Sólo se corta la palabra del visitante.
   No se acota el reloj de éste ni el tamaño de los sitios. -/
namespace CodexBPase
open Salidas Reinicios PrecioLibre ReflejoUnos CodexBReflejo

def columna (a : Nat) := a=0 ∨ a=1 ∨ a=3 ∨ a=6 ∨ a=7

def restoAdmisible (m a q b k M : Nat) : Prop :=
  4≤q ∧ b%2=1 ∧ 9*(b+1)≤2^q*(a+1) ∧ peso q b=2+k ∧
  vuelve m k M ∧ iterar q b+M=3^k*(a+1)

def test (m a z u : Nat) : Prop :=
  ∃ q b k M t y, restoAdmisible m a q b k M ∧ iterar t y=b+2^q*z ∧
    peso t y+2≤u ∧ 2^(t+q)<3^(peso t y+2)

theorem pequena {m a q b k M : Nat} (ha : columna a) (p : b%2=1)
    (l : 9*(b+1)≤2^q*(a+1)) (e : peso q b=2+k)
    (r : vuelve m k M) (s : iterar q b+M=3^k*(a+1)) : 4≤q := by
  have iq:=UltimoImpar.tope q b
  have rng:=rango r
  by_contra! h
  have cl : a≤7 := by unfold columna at ha;omega
  have sm := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2)
    (show q≤3 by omega)) (show a+1≤8 by omega)
  have db : b=1 ∨ b=3 ∨ b=5 ∨ b=7 := by omega
  have dq : q=2 ∨ q=3 := by omega
  have dk : k=0 ∨ k=1 := by omega
  rcases dq with rfl | rfl <;> rcases db with rfl|rfl|rfl|rfl <;>
    rcases dk with rfl|rfl <;> simp [peso,iterar,T] at e s <;>
    unfold columna at ha <;> omega

theorem tomar {d n y : Nat} (h : n≤peso d y) (p : 0<n) :
    ∃ t l, d=t+l ∧ peso l (iterar t y)=n ∧ iterar t y%2=1 := by
  induction d generalizing y with
  | zero => rw [peso] at h;omega
  | succ d ih =>
    by_cases a : n≤peso d (T y)
    · obtain ⟨t,l,e,w,i⟩:=ih a
      exact ⟨t+1,l,by omega,w,i⟩
    rw [peso] at h
    exact ⟨0,d+1,by omega,by rw [iterar,peso];omega,by rw [iterar];omega⟩

theorem llenos {m x : Nat} (p : peso m x=m) :
    2^m*(iterar m x+1)=3^m*(x+1) := by
  have a:=bajo m x
  rw [p] at a
  exact Nat.le_antisymm (FranjaPalabras.ultimo x m) a

theorem cancelar {m d p : Nat} (l : m≤p) (h : p≤d)
    (s : 2^d*3^m≤2^m*3^p) :
    2^(d-m)≤3^(p-m) := by
  have hd : 2^d=2^m*2^(d-m) := by rw [←Nat.pow_add,Nat.add_sub_of_le (by omega)]
  have hp : 3^p=3^m*3^(p-m) := by rw [←Nat.pow_add,Nat.add_sub_of_le l]
  rw [hd,hp,Nat.mul_assoc,Nat.mul_comm (2^(d-m))] at s
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left s (Nat.pow_pos (by decide)))
    (Nat.pow_pos (by decide))

theorem necesario {m d y a z : Nat} (ha : columna a) (p : peso m (a+9*z)=m)
    (r : iterar d y=iterar m (a+9*z)) (c : precio m m d (peso d y) (a+9*z) y) :
    m+2≤peso d y := by
  have l:=UltimoImpar.tope d y
  have t:=c.1
  have v : m≤peso d y := by
    by_contra! h
    have hlt : 2^(m-peso d y)<3^(m-peso d y) :=
      Nat.pow_lt_pow_left (by decide) (by omega)
    have a1:=Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (n:=peso d y) (by decide : 0<2))
    have a2:=Nat.mul_lt_mul_of_pos_right a1 (Nat.pow_pos (n:=peso d y) (by decide : 0<3))
    rw [←Nat.pow_add,Nat.add_sub_of_le (by omega),Nat.mul_assoc,←Nat.pow_add,
        Nat.sub_add_cancel (by omega)] at a2
    exact (Nat.not_le_of_gt a2) (Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l)) t)
  have e:=cancelar v l t
  by_contra! hp
  have d1 : d≤m+1 := by
    by_contra! h
    have w:= Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (show 2≤d-m by omega)) e
    have u:=Nat.le_trans w (Nat.pow_le_pow_right (by decide : 0<3) (show peso d y-m≤1 by omega))
    omega
  by_cases u : peso d y=m
  · rw [u,Nat.sub_self,Nat.pow_zero] at e
    have i : d=m := by
      by_contra! hh
      have :=Nat.pow_le_pow_right (by decide : 0<2) (show 1≤d-m by omega)
      omega
    subst d
    have f:=llenos u
    rw [r,llenos p] at f
    have :=Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) f
    have hy:=c.2 (by rw [u])
    omega
  have op : d=m+1 := by omega
  subst d
  have g:=llenos (show peso (m+1) y=m+1 by omega)
  rw [r,@Nat.pow_succ' 2 m,Nat.mul_assoc,llenos p,@Nat.pow_succ' 3 m,Nat.mul_assoc,
      Nat.mul_left_comm 2, Nat.mul_left_comm 3 (3^m)] at g
  have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) g
  unfold columna at ha
  omega

theorem impar (t : Nat) : 2^t%3=1 ∨ 2^t%3=2 := by
  induction t with
  | zero => decide
  | succ t ih => rw [Nat.pow_succ]; omega

theorem criterio {m a z u : Nat} (ha : columna a) (p : peso m (a+9*z)=m) :
    pase m m u (a+9*z) (iterar m (a+9*z)) ↔ test m a z u := by
  constructor
  · rintro ⟨d,y,r,f,c⟩
    obtain ⟨t,l,e,s,i⟩:=tomar (necesario ha p r c) (by omega)
    have w:=UltimoImpar.tope l (iterar t y)
    let q:=l-m
    have hq : l=q+m := by unfold q;omega
    rw [hq] at s
    rw [e,hq,sumar] at r
    obtain ⟨b,k,M,b1,b2,b3,b4,b5,b6⟩:=resto p r s i
    have ht:=c.1
    rw [e,hq,IntervaloVisita.suma,s] at f ht
    rw [←Nat.add_assoc t,Nat.pow_add 2 (t+q),
        show peso t y+(m+2)=m+(peso t y+2) by omega,Nat.pow_add 3 m] at ht
    rw [Nat.mul_comm (2^(t+q)),Nat.mul_assoc,Nat.mul_comm (2^(t+q))] at ht
    have h1:=Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left ht (Nat.pow_pos (by decide)))
      (Nat.pow_pos (by decide))
    refine ⟨q,b,k,M,t,y,⟨pequena ha b2 b3 b4 b5 b6,b2,b3,b4,b5,b6⟩,b1,by omega,?_⟩
    have hn:=impar (t+q)
    have hn' : 3^(peso t y+2)%3=0 := by rw [Nat.pow_succ,Nat.mul_mod_left]
    omega
  rintro ⟨q,b,k,M,t,y,⟨_,_,_,b4,b5,b6⟩,b1,f,h⟩
  have h1 : peso q (iterar t y)=2+k := by rw [b1,(alzar q b z).2,b4]
  have h2 : iterar q (iterar t y)+M=3^k*(a+9*z+1) := by
    rw [b1,(alzar q b z).1,b4,Nat.pow_add,Nat.add_right_comm,b6]
    ring
  obtain ⟨d,c⟩:=dentro p b5 h2
  have h3 : peso (t+q+m) y=m+(peso t y+2) := by
    rw [IntervaloVisita.suma,IntervaloVisita.suma,sumar]
    omega
  refine ⟨t+q+m,y,by rw [sumar,sumar];exact d,by omega,?_⟩
  have r : 2^(t+q+m)*3^m<2^m*3^peso (t+q+m) y := by
    rw [h3,Nat.pow_add 3 m,Nat.pow_add 2 (t+q),Nat.mul_comm (2^(t+q)),
        Nat.mul_assoc,Nat.mul_comm (2^(t+q))]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h
      (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  exact ⟨Nat.le_of_lt r,fun t=>False.elim (Nat.ne_of_lt r t)⟩

#print axioms pequena
#print axioms tomar
#print axioms necesario
#print axioms criterio
end CodexBPase
