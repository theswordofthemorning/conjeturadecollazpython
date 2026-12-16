/- El predecesor distinto del usado por y fuerza también el paso anterior. -/
import DosTrasRacha
namespace PredecesorSalida
open Salidas RachaDerecha DosTrasRacha

theorem sitio {k A : Nat} (s : Sitio k A) : A%9=2 ∧ A%3=2 := by
  rcases s with ⟨l,h,p⟩|⟨l,h,p⟩ <;> omega

theorem distinto {k A : Nat} (s : Sitio k A) (j : Nat) : iterar j A%3≠0 := by
  induction j with
  | zero => change A%3≠0; have := sitio s; omega
  | succ j ih =>
    rw [sumar j 1]
    change T (iterar j A)%3≠0
    unfold T; split <;> omega

theorem tres {k s v : Nat} (h : 81*k+21=2^s*v) : v%3=0 := by
  have p : 2^s%3≠0 := by
    clear h
    induction s with
    | zero => decide
    | succ s ih =>
      rw [Nat.pow_succ,Nat.mul_mod]
      have z := ih
      omega
  have z : 2^s*v%3=0 := by omega
  rw [Nat.mul_mod] at z
  rcases (show 2^s%3=1 ∨ 2^s%3=2 by omega) with g|g <;> rw [g] at z <;> omega

theorem segundo {k s F : Nat} (h : Rama k s F) (p : 0<s) : F%9=0 := by
  obtain ⟨v,n,_,rfl⟩ := h
  have w := tres n
  cases s with
  | zero => omega
  | succ s =>
    obtain ⟨u,e⟩ := Nat.dvd_of_mod_eq_zero w
    rw [Nat.pow_succ',e,Nat.mul_assoc,Nat.mul_left_comm (3^s) 3]
    omega

theorem bifurcar {b a F : Nat} (h : 2*b+1=F) (r : a≠b) (p : T a=T b) :
    (F%4=1 ∧ 3*(2*a+1)=F) ∨ (F%4=3 ∧ 2*a+1=3*F) := by
  unfold T at p; split at p <;> split at p <;> omega

theorem obligado {k A j : Nat} (a : Sitio k A) (p : iterar j A%3=1) :
    ∃ n, j=n+1 ∧ iterar n A=2*iterar j A := by
  cases j with
  | zero => change A%3=1 at p; have := sitio a; omega
  | succ n =>
    refine ⟨n,rfl,?_⟩
    rw [sumar n 1] at p ⊢
    change T (iterar n A)%3=1 at p
    change iterar n A=2*T (iterar n A)
    unfold T at p ⊢; split at p <;> split <;> omega

theorem dos {k A s F j : Nat} (e : Rama k s F) (p : Otro k A s j) (h : 0<j) :
    ∃ n, j=n+2 ∧ ((F%4=1 ∧ 0<s ∧ 3*(iterar n A+1)=F) ∨
      (F%4=3 ∧ iterar n A+1=3*F)) := by
  obtain ⟨a,f,t⟩ := p
  obtain ⟨_,b,_,c⟩ := final e
  have r := t h
  cases j with
  | zero => omega
  | succ j =>
    rw [show s+2=s+1+1 by omega,sumar j 1,sumar (s+1) 1] at f
    change iterar j A≠iterar (s+1) (81*k+20) at r
    change T (iterar j A)=T (iterar (s+1) (81*k+20)) at f
    rcases bifurcar b r f with ⟨w,q⟩|⟨w,q⟩
    · have s0 : 0<s := by
        cases s with
        | zero =>
          obtain ⟨v,n,_,l⟩ := e
          simp only [Nat.pow_zero,Nat.one_mul] at n l
          have := distinto a j
          omega
        | succ s => omega
      have := segundo e s0
      obtain ⟨n,l,v⟩ := obligado a (by omega : iterar j A%3=1)
      exact ⟨n,by omega,Or.inl ⟨w,s0,by omega⟩⟩
    obtain ⟨n,l,v⟩ := obligado a (by omega : iterar j A%3=1)
    exact ⟨n,by omega,Or.inr ⟨w,by omega⟩⟩

theorem regreso {a b F : Nat} (p : 2*b+1=F)
    (q : (F%4=1 ∧ 3*(a+1)=F) ∨ (F%4=3 ∧ a+1=3*F)) :
    T (T a)=T b ∧ T a≠b := by
  unfold T
  split <;> split <;> split <;> omega

theorem devolver {k A s F n : Nat} (e : Rama k s F) (h : Sitio k A)
    (q : (F%4=1 ∧ 3*(iterar n A+1)=F) ∨ (F%4=3 ∧ iterar n A+1=3*F)) :
    Otro k A s (n+2) := by
  have b := regreso (final e).2.1 q
  refine ⟨h,?_,fun _ => ?_⟩
  · rw [sumar n 2,show s+2=s+1+1 by omega,sumar (s+1) 1]; exact b.1
  rw [show n+2-1=n+1 by omega,sumar n 1]
  exact b.2

#print axioms dos
#print axioms devolver
end PredecesorSalida
