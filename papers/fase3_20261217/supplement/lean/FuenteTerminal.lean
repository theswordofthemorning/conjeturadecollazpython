/- Correspondencia entre terminales distintos de uno y las dos ramas
   de los valores 24n+17. La rama a 16n+11 tiene una sola hoja. -/
import RedHuellas
namespace FuenteTerminal
open Salidas VecinasPrefijo TerminalesHuella FechasTerminales

def Fuente (n s : Nat) := Hoja (16*n+11) s

theorem marca (n : Nat) : FinImpar (16*n+11) (36*n+27) :=
  ⟨2,4*n+3,by omega,by omega,by omega⟩

theorem conservar {a b F : Nat} (f : FinImpar a F) (e : 3*b+1=2*a) :
    FinImpar b F := by
  obtain ⟨r,v,h,o,rfl⟩ := f
  have u := TerminalesHuella.tres (n:=r) (u:=v) (by omega)
  refine ⟨r+1,v/3,?_,by omega,?_⟩
  · rw [Nat.pow_succ',Nat.mul_assoc]
    have z : v=3*(v/3) := by omega
    rw [z,Nat.mul_left_comm] at h
    omega
  rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm]
  exact congrArg (fun j => 3^r*j) (by omega)

theorem mantener {a F s : Nat} (p : a%4=3) (f : FinImpar a F) (z : F%4=3)
    (h : Hoja a s) : FinImpar s F ∧ s%4=3 := by
  obtain ⟨j,r⟩ := h.1
  clear h
  induction r with
  | fin => exact ⟨f,p⟩
  | @paso a b _ _ q _ ih =>
    have e : 3*b+1=2*a := by
      rcases q with v|v|v|⟨_,_,_,G,g,o⟩
      · omega
      · omega
      · omega
      have := unico f g
      omega
    exact ih (by omega) (conservar f e)

theorem valor {n s : Nat} (p : Fuente n s) :
    FinImpar s (36*n+27) ∧ s%4=3 :=
  mantener (by omega) (marca n) (by omega) p

theorem indice {n m s : Nat} (p : Fuente n s) (q : Fuente m s) : n=m := by
  have := unico (valor p).1 (valor q).1
  omega

theorem mismoValor {s t F : Nat} (g : Terminal s) (h : Terminal t)
    (p : FinImpar s F) (q : FinImpar t F) : s=t := by
  obtain ⟨r,u,rs,_,f⟩ := p
  obtain ⟨l,v,lt,_,e⟩ := q
  have eq := f.symm.trans e
  have us : u%3≠0 := by
    intro y
    have z : u=3*(u/3) := by omega
    rw [z,Nat.mul_left_comm] at rs
    exact g ((2*s-1)/3) (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))
  have vt : v%3≠0 := by
    intro y
    have z : v=3*(v/3) := by omega
    rw [z,Nat.mul_left_comm] at lt
    exact h ((2*t-1)/3) (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))
  have rl : r=l := by
    rcases Nat.lt_trichotomy r l with a|a|a
    · obtain ⟨i,w⟩ := Nat.exists_eq_add_of_le a
      rw [w,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc] at eq
      have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3)) eq
      omega
    · exact a
    obtain ⟨i,w⟩ := Nat.exists_eq_add_of_le a
    rw [w,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc] at eq
    have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3)) eq
    omega
  subst l
  rw [Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3)) eq] at rs
  omega

theorem unica {n s t : Nat} (p : Fuente n s) (q : Fuente n t) : s=t :=
  mismoValor p.2 q.2 (valor p).1 (valor q).1

theorem corresponde {s : Nat} (g : 0<s) (t : Terminal s) (u : s≠1) :
    ∃ n, Fuente n s := by
  obtain ⟨c,F,v,d⟩ := (clase g).mp t |>.resolve_left u
  obtain ⟨l,w,a,o,h⟩ := v
  have mod : F%9=0 := by
    match l with
    | 0 => omega
    | 1 => omega
    | m+2 =>
      rw [Nat.pow_add,Nat.mul_comm (3^m),Nat.mul_assoc] at h
      omega
  obtain ⟨b,z⟩ := hay (a:=16*(F/36)+11) (by omega)
  have eq := (valor (n:=F/36) z).1
  rw [show 36*(F/36)+27=F by omega] at eq
  rw [mismoValor t z.2 ⟨l,w,a,o,h⟩ eq]
  exact ⟨_,z⟩

theorem ramaR (n : Nat) : Baja (24*n+17) (16*n+11) :=
  Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))

theorem ramaD (n : Nat) : Baja (24*n+17) (18*n+13) :=
  Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)

#print axioms indice
#print axioms unica
#print axioms corresponde
end FuenteTerminal
