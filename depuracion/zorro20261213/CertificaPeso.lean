/- Tritonas. Certificado de una progresión cruzada a peso efectivo g.
   El representante z ya es 2 módulo 3 y se levanta por 3·2^L. -/
import TestigoPotencia
import PeriodoPotencias
namespace Tritonas.Pesos
open TresMarcas.Ultimo TresMarcas.Ultimo.Potencias Salidas Reinicios

structure Fila where
  k : Nat
  g : Nat
  d : Nat
  t : Nat
  L : Nat
  z : Nat
  w : Nat
  h : Nat

def Fila.j (f : Fila) := 2*f.k-f.d+f.t

def valida (f : Fila) : Bool :=
  let b := iterar f.L (3*f.z+2)
  decide (0<f.z ∧ 3 ∣ f.z+1 ∧ 1≤f.t ∧ f.t≤f.L ∧ f.L≤f.j ∧ f.j≤2*f.k+1 ∧
    f.h+f.d≤2*f.k ∧ f.j-f.L<2^64 ∧
    residuoEn (3^(f.g+1)) 64 (f.j-f.L)=b ∧
    Reinicios.peso f.L (3*f.z+2)+1=f.g ∧
    iterar f.t f.z=f.w+2^(f.L-f.t)*b ∧ Reinicios.peso f.t f.z=f.g ∧
    iterar (f.t-1) f.z%2=1 ∧ iterar f.h f.w=1 ∧ 2*Reinicios.peso f.h f.w=f.h+f.d+2)

theorem cola {h d k w : Nat} (e : h+d≤2*k) (a : iterar h w=1)
    (p : 2*Reinicios.peso h w=h+d+2) :
    iterar (2*k-d) w=1 ∧ Reinicios.peso (2*k-d) w=k+1 := by
  let s := k+1-Reinicios.peso h w
  have v := unoDos (2*s)
  rw [show 2*k-d=h+2*s by unfold s; omega,sumar,sumaPeso,a]
  unfold s at *
  omega

theorem residuo {L j g b : Nat} (l : j-L<2^64)
    (u : residuoEn (3^(g+1)) 64 (j-L)=b) :
    ∃ a, 2^(j-L)=b+3^g*(3*a) := by
  have hm : 1<3^(g+1) := Nat.pow_lt_pow_right (a:=3) (m:=0) (by decide) (by omega)
  have p := Nat.mod_add_div (2^(j-L)) (3^(g+1))
  rw [←exactoEn hm l,u,Nat.pow_succ 3 g] at p
  exact ⟨_,by rw [←Nat.mul_assoc]; exact p.symm⟩

theorem puro (i : Nat) : Reinicios.peso i (2^i)=0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.pow_succ',Reinicios.peso,Salidas.paso (2^i) (Or.inl rfl),ih]
    omega

theorem baseDetallada {f : Fila} (vf : valida f=true) :
    ∃ a, 2^(f.j-f.L)=iterar f.L (3*f.z+2)+3^f.g*(3*a) ∧
      Patron f.k (f.z+2^f.L*(3*a)) f.j f.g f.d ∧
      iterar f.j (3*(f.z+2^f.L*(3*a))+2)=1 := by
  simp only [valida,decide_eq_true_eq] at vf
  obtain ⟨hz,dz,ht,tl,lj,jk,hd,l,r,p,e,q,u,c,h⟩ := vf
  obtain ⟨a,b⟩ := residuo l r
  have iz := alzar f.L (3*f.z+2) (3*(3*a))
  rw [←Nat.mul_assoc (3^_),←Nat.pow_succ,Nat.succ_eq_add_one,p,←b,
    show 3*f.z+2+2^f.L*(3*(3*a))=3*(f.z+2^f.L*(3*a))+2 by grind] at iz
  have de := alzar f.t f.z (2^(f.L-f.t)*(3*a))
  have b' : f.w+2^(f.L-f.t)*iterar f.L (3*f.z+2)+3^f.g*(2^(f.L-f.t)*(3*a)) =
      f.w+2^(2*f.k-f.d) := by
    rw [Nat.mul_left_comm (3^f.g),Nat.add_assoc,←Nat.mul_add,←b,←Nat.pow_add,
      show f.L-f.t+(f.j-f.L)=2*f.k-f.d by unfold Fila.j at *; omega]
  rw [e,q,b',←Nat.mul_assoc (2^f.t),←Nat.pow_add,Nat.add_sub_of_le tl] at de
  have salida : iterar f.j (3*(f.z+2^f.L*(3*a))+2)=1 := by
    rw [←Nat.add_sub_of_le lj,sumar,iz.1,potencia]
  have menor := piso salida
  have col := cola hd c h
  have m := alzar (2*f.k-f.d) f.w 1
  rw [Nat.mul_one,Nat.mul_one,col.1,col.2] at m
  have pc : Proporcional f.k (f.z+2^f.L*(3*a)) f.j f.g := by
    refine ⟨by omega,?_,?_,Or.inr ⟨salida,?_,?_,?_⟩⟩
    · rw [Nat.mul_left_comm]; omega
    · by_cases w : f.j=2*f.k+1
      · right; rw [w] at menor; omega
      left; omega
    · rw [show f.j=f.t+(2*f.k-f.d) by unfold Fila.j; omega,sumar,de.1,m.1]
    · rw [←Nat.add_sub_of_le lj,sumaPeso,iz.1,iz.2,puro,Nat.add_zero,p]
    rw [show f.j=f.t+(2*f.k-f.d) by unfold Fila.j; omega,sumaPeso,de.1,de.2,m.2]
  refine ⟨a,b,⟨pc,Or.inr ⟨salida,f.t-1,by omega,by unfold Fila.j; omega,?_,?_⟩⟩,salida⟩
  · have tr : 2^f.L*(3*a)=2^(f.t-1)*(2*(2^(f.L-f.t)*(3*a))) := by
      rw [←Nat.mul_assoc (2^(f.t-1)),←Nat.pow_succ,Nat.succ_eq_add_one,show f.t-1+1=f.t by omega,
        ←Nat.mul_assoc (2^f.t),←Nat.pow_add,Nat.add_sub_of_le tl]
    rw [tr,(alzar (f.t-1) _ _).1,←Nat.mul_assoc (3^_),Nat.mul_comm (3^_) 2,Nat.mul_assoc]
    omega
  rw [show f.t-1+1=f.t by omega,de.2,Nat.add_zero]

theorem base {f : Fila} (vf : valida f=true) :
    ∃ x, Patron f.k x f.j f.g f.d := by
  obtain ⟨_,_,p,_⟩ := baseDetallada vf
  exact ⟨_,p⟩

theorem serieFila {f : Fila} (vf : valida f=true) (n : Nat) :
    ∃ x, Patron (f.k+3^f.g*n) x (f.j+2*(3^f.g*n)) f.g f.d := by
  obtain ⟨x,p⟩ := base vf
  obtain ⟨_,e⟩ := periodo f.g n
  exact ⟨_,propaga p e⟩

#print axioms cola
#print axioms base
#print axioms serieFila
end Tritonas.Pesos
