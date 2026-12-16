/- Los parámetros r y b distinguen exactamente los antecedentes.
   Si 4j+1=3^e v con 3∤v, los números 2r+b van de 0 a 2e+2. -/
import RegresoTotal
namespace FibraRegreso
open Salidas TramoGeneral RegresoTotal RetornoElegido

variable {j l k r b a p c q t f e v : Nat}

def Valor (j e v : Nat) := 4*j+1=3^e*v ∧ v%3≠0

theorem mismoOrigen (u : Ficha l j r b) (w : Ficha k j r b) : l=k := by
  obtain ⟨a,p,g,_,_,x,h,_,m⟩ := u
  obtain ⟨c,q,y,_,_,z,o,_,n⟩ := w
  have t := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3) (n:=r+b)) (m.symm.trans n)
  subst z
  rw [show c=a by omega] at y
  exact (una g y).1

theorem menor (u : Inicio l a p) (w : Inicio l c q) (g : Bloque a j r b)
    (y : Bloque c j t f) : q≤p := by
  have z := (univoco (fecha u g) (fecha w y)).1
  obtain ⟨m,_,h⟩ := u
  obtain ⟨n,_,x⟩ := w
  by_cases v : q≤p
  · exact v
  have s : a%4=0 := by
    rcases (show p=0 ∨ p=1 by omega) with rfl|rfl <;>
      rcases (show q=1 ∨ q=2 by omega) with rfl|rfl <;> omega
  obtain ⟨_,_,d,l,_,_⟩ := g
  cases r with
  | zero => omega
  | succ r => rw [Nat.pow_succ',Nat.mul_assoc] at l;omega

theorem parametros (u : Ficha l j r b) (w : Ficha l j t f) : r=t ∧ b=f := by
  obtain ⟨a,p,g,h⟩ := u
  obtain ⟨c,q,v,y⟩ := w
  have z := (univoco (fecha g h) (fecha v y)).1
  have i := menor g v h y
  have m := menor v g y h
  have e : p=q := by omega
  have o : r=t := by omega
  subst q t
  have a1 := g.2.2
  have a2 := v.2.2
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<4) (n:=p)) (a1.symm.trans a2)
  subst c
  obtain ⟨_,u,x,a3,_,a4⟩ := h
  obtain ⟨_,w,d,a5,_,a6⟩ := y
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r) (a3.symm.trans a5)
  subst d
  refine ⟨rfl,?_⟩
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;>
    rcases (show f=0 ∨ f=1 by omega) with rfl|rfl <;> try rfl
  · change 36*j+9=3^r*x at a4
    rw [Nat.pow_succ',Nat.mul_assoc] at a6;omega
  change 36*j+9=3^r*x at a6
  rw [Nat.pow_succ',Nat.mul_assoc] at a4;omega

theorem limite (u : Ficha l j r b) (w : Valor j e v) :
    b≤1 ∧ r+b≤e+1 := by
  obtain ⟨a,p,_,z,m,x,h,_,n⟩ := u
  have o := TerminalesHuella.tres (n:=r) (u:=x) (by omega)
  obtain ⟨g,y⟩ := w
  have t : 36*j+9=3^(e+2)*v := by
    rw [Nat.pow_add,Nat.mul_comm (3^e),Nat.mul_assoc];omega
  by_cases d : r+b≤e+1
  · exact ⟨m,d⟩
  obtain ⟨i,q⟩ := Nat.exists_eq_add_of_le (by omega : e+2≤r+b)
  rw [q,Nat.pow_add 3 (e+2),Nat.mul_assoc] at n
  have a := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3) (n:=e+2)) (t.symm.trans n)
  rw [show x=3*(x/3) by omega,Nat.mul_left_comm] at a
  omega

theorem construir (w : Valor j e v) (g : b≤1) (h : r+b≤e+1) : ∃ l, Ficha l j r b := by
  obtain ⟨c,_⟩ := w
  obtain ⟨i,t⟩ := Nat.exists_eq_add_of_le h
  let u := 3^(i+1)*v
  have o : v%2=1 := by
    have y : 3^e%2=1 := by rw [Nat.pow_mod];simp
    have f := congrArg (· % 2) c
    rw [Nat.mul_mod (3^e),y] at f
    omega
  have y : u%2=1 := impar o _
  have z : 2^r*u%3=0 := by
    unfold u
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (2^r)]
    omega
  have a : 0<2^r*u := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  obtain ⟨l,p,q⟩ := volver (a:=2^r*u-1) (by omega)
  refine ⟨l,_,p,q,by omega,g,u,by omega,y,?_⟩
  unfold u
  rw [←Nat.mul_assoc,←Nat.pow_add,show r+b+(i+1)=e+2 by omega,
      Nat.pow_add,Nat.mul_comm (3^e),Nat.mul_assoc]
  omega

#print axioms mismoOrigen
#print axioms parametros
#print axioms limite
#print axioms construir
end FibraRegreso
