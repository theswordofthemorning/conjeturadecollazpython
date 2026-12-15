/- En la primera ruptura de la separación, PIP no da F ni terna.
   En PP la visita al centro equivale a la del izquierdo anterior. -/
import PalabraDos
namespace RamaImpar.Dos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

theorem margenExtra {n H r : Nat} (p : 11≤peso 16 n) (l : Espaciada n H r) :
    2*2^H<3^peso H n ∧ (r=0 → 8*2^H<3*3^peso H n) := by
  induction l with
  | base r =>
    have := Nat.pow_le_pow_right (by decide : 0<3) p
    constructor <;> omega
  | @impar h r v u ih =>
    rw [(ultimo h _).2,u,Nat.pow_succ,Nat.pow_succ 3]
    constructor <;> omega
  | @par h r v u a b ih =>
    rw [(ultimo (h+1) _).2,a,Nat.add_zero,(ultimo h _).2,u,Nat.pow_add 2 h 2,Nat.pow_succ 3]
    have := ih.2 rfl
    constructor <;> omega

theorem hayMargen {n h : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (a : Separados n h) (b : 16<h) (e : iterar h n%2=0) :
    2^(h+1)<3^peso (h+1) n := by
  have v : Espaciada n h 1 := leeSeparados a (by omega) (by intro i g t u; omega)
  rw [(ultimo h n).2,e,Nat.add_zero,Nat.pow_succ']
  exact (margenExtra (by have := pesoPendiente p; omega) v).1

theorem terminaIP {n h : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (a : Separados n (h+1)) (b : 16≤h) (i : iterar h n%2=1)
    (e : iterar (h+1) n%2=0) :
    iterar (h+2) n%3=1 ∧
    ¬Listo n (h+2) (peso (h+2) n+2) (iterar (h+2) n) ∧
    ¬Listo n (h+2) (peso (h+2) n+3) (3*iterar (h+2) n+1) := by
  have u := dosEntrePares p a (by omega)
  have x : iterar (h+1) n%3=2 := by
    rw [(ultimo h n).1]
    rcases marcha (iterar h n) with ⟨_,_⟩|⟨_,_⟩ <;> omega
  refine ⟨?_,pasaPar e (hayMargen p a (by omega) e) x ⟨u.1,u.2.2⟩⟩
  rw [(ultimo (h+1) n).1]
  rcases marcha (iterar (h+1) n) with ⟨_,_⟩|⟨_,_⟩ <;> omega

theorem parPorIzquierda {n h z : Nat} (p : 0<n)
    (a : ¬Listo n h (peso h n+2) (iterar h n))
    (g : 2^(h+1)<3^peso (h+1) n)
    (e : iterar h n%2=0) (x : iterar h n=3*z+1) :
    Directa n (h+1) ↔ Listo n h (peso h n+1) z := by
  have q : 2*iterar (h+1) n=iterar h n := by
    rw [(ultimo h n).1]
    rcases marcha (iterar h n) with ⟨_,_⟩|⟨_,_⟩ <;> omega
  have w : peso (h+1) n=peso h n := by rw [(ultimo h n).2,e,Nat.add_zero]
  rw [directaListo p,w]
  constructor
  · rintro ⟨m,j,v,l,y,t,c⟩
    cases j with
    | zero =>
      rw [show peso 0 m=0 by simp [peso],Nat.sub_zero,Nat.pow_zero,Nat.one_mul,Nat.pow_add] at c
      rw [w] at g
      omega
    | succ j =>
      rw [(ultimo j m).1] at y
      rw [(ultimo j m).2] at t c
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ 2 h] at c
      rcases marcha (iterar j m) with ⟨u,b⟩|⟨u,b⟩
      · rw [u,Nat.add_zero (peso j m)] at c
        exact (a ⟨m,j,v,l,by omega,by omega,by omega⟩).elim
      · rw [u,show peso h n+2=peso h n+1+1 by omega,Nat.add_sub_add_right] at c
        exact ⟨m,j,v,l,by omega,by omega,by omega⟩
  · intro d
    have y : iterar 1 z=iterar (h+1) n := by
      rw [iterar,iterar]
      rcases marcha z with ⟨_,_⟩|⟨_,_⟩ <;> omega
    have t := sigueListo d 1
    rwa [y,show peso 1 z=1 by simp [peso]; omega] at t

theorem terminaPP {n h : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (a : Separados n (h+1)) (b : 16≤h) (i : iterar h n%2=0)
    (e : iterar (h+1) n%2=0) (n0 : 0<n) :
    iterar (h+2) n%3=2 ∧
    (Directa n (h+2) ↔ Listo n (h+1) (peso (h+1) n+1) (iterar (h+1) n/3)) := by
  have u := dosEntrePares p a (by omega)
  have x : iterar h n%3=2 := by
    have t := (a h b (by omega) i).1
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h≠0 by omega)
    have j := antesDelPar a (by omega) (by omega) i
    rw [(ultimo k n).1]
    rcases marcha (iterar k n) with ⟨_,_⟩|⟨_,_⟩ <;> omega
  have y : iterar (h+1) n%3=1 := by
    rw [(ultimo h n).1]
    rcases marcha (iterar h n) with ⟨_,_⟩|⟨_,_⟩ <;> omega
  refine ⟨?_,parPorIzquierda n0 u.1 (hayMargen p a (by omega) e) e (by omega)⟩
  rw [(ultimo (h+1) n).1]
  rcases marcha (iterar (h+1) n) with ⟨_,_⟩|⟨_,_⟩ <;> omega

#print axioms margenExtra
#print axioms terminaIP
#print axioms parPorIzquierda
#print axioms terminaPP
end RamaImpar.Dos
