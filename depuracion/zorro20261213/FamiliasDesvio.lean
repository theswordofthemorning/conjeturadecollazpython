/- El índice de salida y el visitante en los bordes de los dos desvíos. -/
import DesvioDerecha
import ProgresionesVisitante
namespace FamiliasDesvio
open Salidas RachaDerecha DesvioDerecha ProgresionesVisitante

def Familia (d M r s k A : Nat) :=
  ∃ u, k=r+M*u ∧ A=81*(s+2^d*u)+20

def Veintidos := Familia 22 4782969 3835215 3363195
def Veintitres := Familia 23 14348907 12692565 7420283
def Veintiocho (k A : Nat) :=
  Familia 28 387420489 712891 493947 k A ∨ Familia 28 387420489 206198978 142870907 k A

theorem linea {k l M P r s : Nat} (a : M.Coprime P) (b : r<M)
    (h : P*k+M*s=M*l+P*r) : ∃ u, k=r+M*u ∧ l=s+P*u := by
  have y : M ∣ P*(k+M-r) := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right M s)).mpr
    have t := Nat.mul_le_mul_left P (show r≤k+M by omega)
    rw [Nat.mul_add] at t
    rw [Nat.mul_sub,Nat.mul_add,show P*k+P*M-P*r+M*s=M*l+P*M by omega]
    exact Nat.dvd_add (Nat.dvd_mul_right M l) (Nat.dvd_mul_left M P)
  obtain ⟨t,e⟩ := a.dvd_of_dvd_mul_left y
  cases t with
  | zero => rw [Nat.mul_zero] at e; omega
  | succ u =>
    rw [Nat.mul_succ] at e
    have v : k=r+M*u := by omega
    refine ⟨u,v,?_⟩
    rw [v,Nat.mul_add,Nat.mul_left_comm P M] at h
    apply Nat.eq_of_mul_eq_mul_left (show 0<M by omega)
    rw [Nat.mul_add]
    omega

theorem excluir {n D c k l : Nat} (h : l≤k) (v : 3^n*9≤2^n*2^D)
    (w : 3^n*3<2^n*c) : 2^n*(c+2^D*k)≠3^n*(9*l+2+1) := by
  rw [show 9*l+2+1=9*l+3 by omega,Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,
      ← Nat.mul_assoc (3^n),Nat.add_comm (2^n*c)]
  exact Nat.ne_of_gt (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul v h) w)

theorem centrar {n D c r s k l : Nat}
    (h : 2^n*(c+2^D*k)=3^n*(81*l+20+1))
    (e : 2^n*(c+2^D*r)=3^n*(81*s+20+1)) :
    2^(n+D)*k+3^(n+4)*s=3^(n+4)*l+2^(n+D)*r := by
  rw [Nat.pow_add,Nat.pow_add, show 3^4=81 by decide,
    Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc]
  rw [show 81*l+20+1=81*l+21 by omega,Nat.mul_add,Nat.mul_add] at h
  rw [show 81*s+20+1=81*s+21 by omega,Nat.mul_add,Nat.mul_add] at e
  omega

theorem borde22 {k A : Nat} (s : Sitio k A) (u : Uno k A 22) :
    Veintidos k A := by
  have e := u.2.2.1 rfl
  clear u
  rcases s with ⟨l,h,rfl⟩|⟨l,h,rfl⟩
  · exfalso
    exact excluir h (by decide) (by decide) e
  obtain ⟨t,f,v⟩ := linea (k:=k) (l:=l) (r:=3835215) (s:=3363195)
    (by decide : Nat.Coprime 4782969 (2^22)) (by decide) (centrar e (by decide))
  exact ⟨t,f,by rw [v]⟩

theorem borde23 {k A : Nat} (s : Sitio k A) (u : Uno k A 23) :
    Veintitres k A := by
  have e := u.2.2.2 rfl
  clear u
  rcases s with ⟨l,h,rfl⟩|⟨l,h,rfl⟩
  · exfalso
    exact excluir h (by decide) (by decide) e
  obtain ⟨t,f,v⟩ := linea (k:=k) (l:=l) (r:=12692565) (s:=7420283)
    (by decide : Nat.Coprime 14348907 (2^23)) (by decide) (centrar e (by decide))
  exact ⟨t,f,by rw [v]⟩

theorem borde28 {k A : Nat} (s : Sitio k A) (u : Dos k A 28) :
    Veintiocho k A := by
  have e := u.2.2
  clear u
  rcases s with ⟨l,h,rfl⟩|⟨l,h,rfl⟩
  · exfalso
    rcases e with e|e <;> exact excluir h (by decide) (by decide) e
  rcases e with e|e
  · obtain ⟨t,f,v⟩ := linea (k:=k) (l:=l) (r:=712891) (s:=493947)
      (by decide : Nat.Coprime 387420489 (2^28)) (by decide) (centrar e (by decide))
    exact Or.inl ⟨t,f,by rw [v]⟩
  obtain ⟨t,f,v⟩ := linea (k:=k) (l:=l) (r:=206198978) (s:=142870907)
    (by decide : Nat.Coprime 387420489 (2^28)) (by decide) (centrar e (by decide))
  exact Or.inr ⟨t,f,by rw [v]⟩

#print axioms linea
#print axioms borde22
#print axioms borde23
#print axioms borde28
end FamiliasDesvio
