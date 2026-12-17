/- Se cuenta el reloj incluso tras 1. Dos puntos se reúnen cuando
   coinciden tanto el valor de T como la hora acumulada. -/
import ListaTerminales
namespace RelojComun
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal PesoFlechas PesoPrefijo

def mover (p : Punto) (n : Nat) : Punto := (iterar n p.1, p.2+pares p.1 n)
def Comun (p q : Punto) := ∃ m n, mover p m=mover q n

variable {a b c i m n F : Nat} {p q r : Punto}

theorem suma (a m n : Nat) : pares a (m+n)=pares a m+pares (iterar m a) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ,pares,ih,sumar m n]
    simp only [pares]
    split <;> omega

theorem prolongar (p : Punto) (m n : Nat) : mover (mover p m) n=mover p (m+n) := by
  simp only [mover,sumar,suma,Nat.add_assoc]

theorem vuelta (u : Comun p q) : Comun q p := by
  obtain ⟨m,n,h⟩ := u
  exact ⟨n,m,h.symm⟩

theorem unir (u : Comun p q) (v : Comun q r) : Comun p r := by
  obtain ⟨a,b,h⟩ := u
  obtain ⟨c,d,k⟩ := v
  refine ⟨a+c,d+b,?_⟩
  rw [← prolongar,← prolongar,h,← k,prolongar,prolongar,Nat.add_comm b c]

theorem ruta (p : Punto) (n : Nat) : Comun p (mover p n) := ⟨n,0,rfl⟩

theorem par (h : a%2=0) (i : Nat) : Comun (a,i) (a/2,i+1) := by
  have e : mover (a,i) 1=(a/2,i+1) := by
    simp [mover,iterar,T,pares,h]
  rw [← e]
  exact ruta _ _

theorem impar (h : a%2=1) (i : Nat) : Comun (a,i) (T a,i) := by
  have e : mover (a,i) 1=(T a,i) := by
    simp [mover,iterar,pares,h]
  rw [← e]
  exact ruta _ _

theorem erre (d : 3*b+1=2*a) (i : Nat) : Comun (a,i) (b,i) := by
  have h : T b=a := Salidas.paso a (Or.inr ⟨by omega,d⟩)
  rw [← h]
  exact vuelta (impar (by omega) i)

theorem de (d : a%4=1) (h : 4*b=3*a+1) (i : Nat) : Comun (a,i) (b,i+1) := by
  have e : T a=2*b := Salidas.paso _ (Or.inr ⟨by omega,by omega⟩)
  have y := impar (a:=a) (by omega) i
  rw [e] at y
  have z := par (a:=2*b) (by omega) i
  rw [show 2*b/2=b by omega] at z
  exact unir y z

theorem racha (f : FinImpar a F) (i : Nat) : Comun (a,i) (F-1,i) := by
  obtain ⟨k,u,h,b,rfl⟩ := f
  induction k generalizing a u with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at h ⊢
    rw [show u-1=a by omega]
    exact ⟨0,0,rfl⟩
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    have v : T a+1=2^k*(3*u) := by
      rw [Nat.mul_left_comm]
      unfold T
      split <;> omega
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact unir (impar (by omega) i) (ih (3*u) v (by omega))

theorem vecina (v : a%2=1) (w : ∃ F, FinImpar a F ∧ F%4=1) (i : Nat) :
    Comun (a,i) (a/2,i+1) := by
  rw [show a=2*(a/2)+1 by omega] at w
  obtain ⟨G,h,d⟩ := InversaHuellas.mitad.mp w
  have e : FinImpar a (3*G) := by
    obtain ⟨k,u,r,m,rfl⟩ := h
    exact ⟨k+1,u,by rw [Nat.pow_succ',Nat.mul_assoc]; omega,m,
      by rw [Nat.pow_succ',Nat.mul_assoc]⟩
  have x := unir (racha e i) (par (a:=3*G-1) (by omega) i)
  have y := unir x (par (a:=(3*G-1)/2) (by omega) (i+1))
  have z := unir (racha h (i+1)) (par (a:=G-1) (by omega) (i+1))
  have q := unir z (impar (a:=(G-1)/2) (by omega) (i+1+1))
  rw [show T ((G-1)/2)=(3*G-1)/2/2 by unfold T; split <;> omega] at q
  exact unir y (vuelta q)

theorem inicioComun (g : 0<a) (i : Nat) : Comun (a,i) (I a i) := by
  induction a using Nat.strongRecOn generalizing i with
  | ind a ih =>
    by_cases t : Terminal a
    · rw [(fin g t i).1]
      exact ⟨0,0,rfl⟩
    obtain ⟨b,l⟩ := Classical.byContradiction (fun q : ¬∃ b, Baja a b =>
      t fun b z => q ⟨b,z⟩)
    have k : 1<a := by have := menor g l; omega
    by_cases r : a%3=2
    · have f : 3*((2*a-1)/3)+1=2*a := by omega
      rw [ir r f]
      exact unir (erre f i) (ih _ (by omega) (by omega) _)
    by_cases d : a%4=1
    · have h : 4*((3*a+1)/4)=3*a+1 := by omega
      rw [idoble k r d h]
      exact unir (de d h i) (ih _ (by omega) (by omega) _)
    have e : b=a/2 := by unfold Baja at l; omega
    subst b
    rw [im k r d l]
    apply unir _ (ih (a/2) (by omega) (by omega) _)
    rcases l with o|o|o|o
    · exact par o.1 i
    · omega
    · omega
    exact vecina o.2.1 o.2.2.2 i

theorem flecha {s n : Nat} (f : Fuente n s) (i : Nat) :
    Comun (s,i) (I (18*n+13) (i+1)) := by
  have l := unir (racha (valor f).1 i) (par (a:=36*n+27-1) (by omega) i)
  rw [show (36*n+27-1)/2=18*n+13 by omega] at l
  exact unir l (inicioComun (by omega) _)

theorem trasladar {U : Nat → Prop} (w : Avance U p q) : Comun p q := by
  induction w with
  | cero => exact ⟨0,0,rfl⟩
  | uno i => exact de (by decide) (by decide) i
  | arco i _ f => exact flecha f i
  | suma _ _ u v => exact unir u v

end RelojComun
#print axioms RelojComun.vecina
#print axioms RelojComun.inicioComun
#print axioms RelojComun.flecha
#print axioms RelojComun.trasladar
