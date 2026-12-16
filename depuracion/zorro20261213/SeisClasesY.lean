/- Reconocer desde k si el primer regreso de y_k a dos módulo nueve
   vuelve a tener presentación derecha. -/
import UnicoApoyoY
namespace SeisClasesY
open Salidas RegresoTotal TramoGeneral RetornoElegido AntecedentesY

def Seis (k : Nat) := k%8=3 ∨ k%16=7 ∨ k%32=8 ∨
  k%64=24 ∨ k%64=28 ∨ k%128=60

variable {a p j k t r b : Nat}

theorem restos (x : a%9≠8) (y : Bloque a j r b) :
    j%9=2 ↔ (a+1)%8=0 ∨ (a+1)%16=12 := by
  obtain ⟨m,w,u,h,o,f⟩ := y
  have v := TerminalesHuella.tres (n:=r) (u:=u) (by omega)
  match r with
  | 0 | 1 | 2 =>
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;> omega
  | i+3 =>
    rw [Nat.pow_add,Nat.mul_comm (2^i),Nat.mul_assoc] at h
    rw [show i+3+b=3+(i+b) by omega,Nat.pow_add,Nat.mul_assoc,
        show u=3*(u/3) by omega,Nat.mul_left_comm (3^(i+b)) 3] at f
    omega

theorem ocho (x : (a+1)%27=9) (y : Bloque a j r b) :
    j%9=2 ↔ (a+1)%4=0 ∨ (a+1)%8=2 := by
  obtain ⟨m,w,u,h,o,f⟩ := y
  have v := TerminalesHuella.tres (n:=r) (u:=u) (by omega)
  have z : u%9=0 := by
    rw [show u=3*(u/3) by omega,Nat.mul_left_comm] at h
    have := TerminalesHuella.tres (n:=r) (u:=u/3) (by omega)
    omega
  match r with
  | 0 | 1 =>
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;> omega
  | i+2 =>
    rw [Nat.pow_add,Nat.mul_comm (2^i),Nat.mul_assoc] at h
    rw [show i+2+b=2+(i+b) by omega,Nat.pow_add,Nat.mul_assoc,
        show u=9*(u/9) by omega,Nat.mul_left_comm (3^(i+b)) 9] at f
    omega

theorem reduce (a i : Nat) (k : a=81*i+5 ∨ a=81*i+62 ∨ a=81*i+20) :
    (a+1)%8=(a+1-80*i)%8 ∧ (a+1)%16=(a+1-80*i)%16 ∧
    (a+1)%4=(a+1-80*i)%4 := by
  have x : a+1=a+1-80*i+16*(5*i) := by omega
  have r (m : Nat) : (m+16*(5*i))%8=m%8 ∧ (m+16*(5*i))%16=m%16 ∧
      (m+16*(5*i))%4=m%4 := by
    rw [Nat.add_mod _ _ 8,Nat.add_mod _ _ 16,Nat.add_mod _ _ 4]
    omega
  have z := r (a+1-80*i)
  rw [←x] at z
  exact z

theorem directa (u : Inicio (9*k+2) a p) (y : Bloque a j r b) (g : a%4≠0 ∨ a%9=8) :
    j%9=2 ↔ Seis k := by
  obtain ⟨h,_,e⟩ := u
  unfold Seis
  rcases (show p=0 ∨ p=1 ∨ p=2 by omega) with rfl|rfl|rfl
  · have x := reduce a k (by omega)
    rw [restos (by omega) y,x.1,x.2.1,show a+1-80*k=k+21 by omega]
    have : k%4≠0 := by omega
    clear e g x y
    omega
  · have x := reduce a (k/4) (by omega)
    rw [restos (by omega) y,x.1,x.2.1,show a+1-80*(k/4)=k/4+6 by omega]
    have : k%4=0 ∧ k%16≠12 := by omega
    clear e g x y
    omega
  have x := reduce a (k/16) (by omega)
  rw [ocho (by omega) y,x.2.2,x.1,show a+1-80*(k/16)=k/16+63 by omega]
  have : k%16=12 := by omega
  clear e g x y
  omega

theorem clases (f : Primero (9*k+2) j t) : j%9=2 ↔ Seis k := by
  obtain ⟨a,p,g,m⟩ := salida (9*k+2)
  obtain ⟨z,r,b,y⟩ := posible g.2.1 m
  rw [(univoco f (fecha g y)).2]
  exact directa g y m

theorem vuelve (k : Nat) : (∃ m, Anterior (9*m+2) k) ↔ Seis k := by
  constructor
  · rintro ⟨m,t,f⟩
    exact (clases f).mp (by omega)
  obtain ⟨j,r,b,p⟩ := total (9*k+2)
  obtain ⟨t,g⟩ := caracterizacion.mpr ⟨r,b,p⟩
  intro u
  have := (clases g).mpr u
  exact ⟨j/9,t,by rw [show 9*(j/9)+2=j by omega];exact g⟩

#print axioms restos
#print axioms ocho
#print axioms directa
#print axioms clases
#print axioms vuelve
end SeisClasesY
