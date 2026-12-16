/- Una misma bajada final para toda la fibra del regreso.
   Se usa fecha cero en cada origen, incluidos los no distinguidos. -/
import CuentaRegreso
namespace ComunRegreso
open Salidas VecinasPrefijo TerminalesHuella TramoGeneral RegresoTotal RetornoElegido
open FibraRegreso

variable {a p i j l r b e v : Nat}

theorem quitar (x p : Nat) : Ruta (4^p*x) x := by
  induction p with
  | zero => rw [Nat.pow_zero,Nat.one_mul];exact mismo _
  | succ p ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    have u : Baja (4*(4^p*x)) (2*(4^p*x)) := Or.inl ⟨by omega,by omega⟩
    have w : Baja (2*(4^p*x)) (4^p*x) := Or.inl ⟨by omega,by omega⟩
    exact unir (uno u) (unir (uno w) ih)

theorem escalera (h : a+1=2^r*(3^(i+1)*v)) :
    Ruta a (2^(r+i)*(3*v)-1) := by
  induction i generalizing r a with
  | zero =>
    rw [Nat.add_zero,Nat.pow_one] at *
    rw [←h, Nat.add_sub_cancel];exact mismo _
  | succ i ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (2^r)] at h
    let w := 2^(r+1)*(3^(i+1)*v)
    have t : w=2*(2^r*(3^(i+1)*v)) := by unfold w;rw [Nat.pow_succ',Nat.mul_assoc]
    have u : Baja a (w-1) := Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
    have f := ih (r:=r+1) (a:=w-1) (show w-1+1=w by omega)
    rw [show r+1+i=r+(i+1) by omega] at f
    exact unir (uno u) f

def centro (e v : Nat) := 2^e*(3*v)-1

theorem final (w : Valor j e v) : Baja (2^(e+1)*(3*v)-1) (centro e v) := by
  have u : 0<v := by have := w.2;omega
  have k := Nat.mul_le_mul_right (3*v) (Nat.two_pow_pos e)
  have o : v%2=1 := by
    have t := congrArg (· % 2) w.1
    rw [Nat.mul_mod (3^e),show 3^e%2=1 by rw [Nat.pow_mod];simp] at t
    omega
  have f : FinImpar (2^(e+1)*(3*v)-1) (36*j+9) := by
    refine ⟨e+1,3*v,?_,by omega,?_⟩
    · rw [Nat.pow_succ',Nat.mul_assoc];omega
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (3^e)]
    have := w.1
    omega
  unfold centro
  rw [Nat.pow_succ',Nat.mul_assoc] at f ⊢
  exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,_,f,by omega⟩))

theorem camino (w : Valor j e v) (y : Ficha l j r b) : Ruta (9*l+2) (centro e v) := by
  have z := (FibraRegreso.limite y w).2
  obtain ⟨i,g⟩ := Nat.exists_eq_add_of_le z
  obtain ⟨a,p,⟨_,_,t⟩,_,o,u,h,_,f⟩ := y
  have n : 36*j+9=3^(r+b)*(3^(i+1)*v) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,show r+b+(i+1)=e+2 by omega,
        Nat.pow_add,Nat.mul_comm (3^e),Nat.mul_assoc]
    have := w.1
    omega
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3) (n:=r+b)) (f.symm.trans n)
  rw [eq] at h
  have s := escalera h
  rw [t]
  refine unir (quitar _ _) (unir s ?_)
  rcases (show r+i=e ∨ r+i=e+1 by omega) with x|x
  · rw [x];exact mismo _
  rw [x];exact uno (final w)

theorem comun (j : Nat) : ∃ t, ∀ l i, Primero l j i → Hoja (9*l+2) t := by
  obtain ⟨e,v,w,_⟩ := CuentaRegreso.todos j
  have k := Nat.mul_le_mul_right (3*v) (Nat.two_pow_pos e)
  have f := w.2
  obtain ⟨t,h⟩ := hay (a:=centro e v) (by unfold centro;omega)
  refine ⟨t,fun l i p => ?_⟩
  obtain ⟨r,b,q⟩ := caracterizacion.mp ⟨i,p⟩
  exact ⟨unir (camino w q) h.1,h.2⟩

#print axioms escalera
#print axioms final
#print axioms camino
#print axioms comun
end ComunRegreso
