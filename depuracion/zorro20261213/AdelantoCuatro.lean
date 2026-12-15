/- Primera visita física de cuatro pasos frente a uno. -/
import MarcaCuatro
namespace Franjas.Cuarta
open Salidas Reinicios AlturaVecinas Capas Plazos Escala
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

theorem entrar {n : Nat} (e : n%2097152=1989627) : En n 21 (Estable n) := by
  let t := n/2097152
  have y : 1989627+2^21*t=n := e ▸ Nat.mod_add_div n 2097152
  have z : 1989628+2^21*t=n+1 := by omega
  obtain ⟨x,p⟩ := alzar 21 1989627 t
  obtain ⟨u,q⟩ := alzar 21 1989628 t
  rw [y,show iterar 21 1989627=4537745 by decide,show peso 21 1989627=14 by decide] at x
  rw [y,show peso 21 1989627=14 by decide] at p
  rw [z,show iterar 21 1989628=1512583 by decide,show peso 21 1989628=13 by decide] at u
  rw [z,show peso 21 1989628=13 by decide] at q
  exact Cuarta.ubicar inicial (by simp [Figura,p,q,x,u]; omega)
    (by change iterar 21 n%81=44; omega) (by unfold Dentro; dsimp; omega) (by omega)

theorem hasta {n h k : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : k≤h) (no : ¬Visita n k 1) (i : Nat) (u : 21≤i) (v : i≤k)
    (antes : ∀ j, 21<j → j<i → ¬En n j Marca) :
    En n i (Final n) ∨ En n i (Estable n) ∧ Sin 5 n (iterar i n) := by
  have r := (residuo hn l).2.1
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases c : i+1=21
    · rw [c]
      exact .inr ⟨entrar r,fun j hj => primeras r (Nat.le_refl 21) j (by omega)⟩
    have m := ih (by omega) (by omega) (fun j b t => antes j b (by omega))
    have x : En n i (Estable n) ∧ Sin 5 n (iterar i n) := by
      rcases m with m|m
      · by_cases p : i=21
        · have t := (entrar r)
          rw [p]
          exact ⟨t,fun j hj => primeras r (Nat.le_refl 21) j (by omega)⟩
        exact (antes i (by omega) (by omega) m.1).elim
      exact m
    have d := Una.desplazar81 l i (by omega)
    rw [show h-i=h-(i+1)+1 by omega] at d
    have f : Sin 4 n (iterar (i+1) n) :=
      (conservar tablas.1 hn l a no (i+1) u v).2
    rw [(ultimo i n).1] at f
    unfold En
    rw [(ultimo i n).1,(ultimo i (n+1)).1,(ultimo i n).2,(ultimo i (n+1)).2]
    exact paso (by omega) (by omega) d x.1 (fun j hj => x.2 j (by omega)) f

theorem necesaria {n h k : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : k≤h) (no : ¬Visita n k 1) (hay : Visita n k 4) :
    ∃ i≤k, Punto n i ∧ En n i (Final n) ∧ Certificado n i 4 ∧
      ∀ j<i, ¬Visita n j 4 := by
  obtain ⟨i,m,b,_,g,_,x,y,z,d,_,e,_⟩ := completa hn l
  have c : Certificado n i 4 :=
    ⟨4,m,b,Nat.le_refl _,by have := g.1; omega,x,y,z,Nat.le_of_lt d,e⟩
  have antes := fun j (u : 21<j) (v : j<i) => (g.2.2.2 j (by omega) v).2.2
  have falta (j : Nat) (u : j<i) (v : j≤k) : ¬Visita n j 4 := by
    rintro ⟨o,f,t,w,r,_,p,h⟩
    by_cases s : o≤21
    · have := primeras (residuo hn l).2.1 s t (by omega) r h
      omega
    rcases hasta hn l a no o (by omega) (by omega)
      (fun b q y => antes b q (by omega)) with b|b
    · exact antes o (by omega) (by omega) b.1
    have := b.2 t (by omega) r h
    omega
  have ik : i≤k := Nat.le_of_not_lt fun t => falta k t (Nat.le_refl _) hay
  refine ⟨i,ik,g,?_,c,fun j u => falta j u (by omega)⟩
  rcases hasta hn l a no i (by have := g.1; omega) ik antes with t|t
  · exact t
  obtain ⟨j,u,v,_,w,q⟩ := fisica c
  have := t.2 j (by omega) u q
  omega

theorem desdeMarca {n k i : Nat} (b : i≤k) (c : Certificado n i 4) :
    Visita n k 4 := by
  obtain ⟨j,m,s,d,e,g,u,v,w,p⟩ := c
  let t := n/2^i
  have f := p t
  have y : n%2^i+2^i*t=n := Nat.mod_add_div n (2^i)
  rw [y] at f
  exact ⟨i,b,j,by omega,_,by omega,by have := Nat.mul_le_mul_right t w; omega,f⟩

theorem equivalenciaMarca {n h k : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : k≤h) (no : ¬Visita n k 1) :
    (Visita n k 4 ↔ ∃ i≤k, 21<i ∧ En n i (Final n)) ∧ (Visita n k 4 ↔ Afin n k 4) := by
  constructor
  · constructor
    · intro v
      obtain ⟨i,b,p,f,_⟩ := necesaria hn l a no v
      exact ⟨i,b,by have := p.1; omega,f⟩
    rintro ⟨i,b,hg,g⟩
    obtain ⟨m,u,v,_,s,_,d,e,f,k',_,p',_⟩ := completa hn l
    have mi : m≤i := by
      apply Nat.le_of_not_lt
      intro o
      exact (s.2.2.2 i (by omega) o).2.2 g.1
    exact desdeMarca (by omega : m≤k) ⟨4,u,v,by omega,by have := s.1; omega,d,e,f,
      Nat.le_of_lt k',p'⟩
  constructor
  · intro v
    obtain ⟨i,b,_,_,p,_⟩ := necesaria hn l a no v
    exact ⟨i,b,p⟩
  rintro ⟨i,b,c⟩
  exact desdeMarca b c

#print axioms necesaria
#print axioms equivalenciaMarca

theorem reduccion {n h k J : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : k≤h) (b : J≤15) (uno : Visita n k 1 → Afin n k 1) :
    Visita n k J ↔ Afin n k J := by
  constructor
  · intro v
    have pos : 1≤J := by
      obtain ⟨i,p,j,q,u,_,d,e⟩ := v
      by_cases t : j=0
      · rw [t,iterar] at e; have := (l.1 i (by omega)).1; omega
      omega
    by_cases w : Visita n k 1
    · obtain ⟨i,p,c⟩ := uno w
      exact ampliar p pos c
    by_cases t : J≤3
    · exfalso
      apply w
      apply (primerasVisitas hn l a).1.mpr
      obtain ⟨i,p,j,q,u,r⟩ := v
      exact ⟨i,p,j,by omega,u,r⟩
    by_cases y : Visita n k 4
    · obtain ⟨i,p,c⟩ := (equivalenciaMarca hn l a w).2.mp y
      exact ampliar p (by omega : 4≤J) c
    have g : 5≤J := by
      by_cases r : J=4
      · subst J; exact (y v).elim
      omega
    exact (Quinto.equivalenciaQuinto hn l a y g b).2.mp v
  rintro ⟨i,p,c⟩
  obtain ⟨j,u,t,q,w,y⟩ := fisica c
  have pos : 0<u := by
    by_cases h0 : u=0
    · rw [h0,nula] at y; have := (l.1 i (by omega)).1; omega
    omega
  exact ⟨i,p,j,by omega,u,pos,w,y⟩

theorem bastaUno {n h k : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h) (a : k≤h) :
    (∀ J≤15, Visita n k J ↔ Afin n k J) ↔ (Visita n k 1 → Afin n k 1) :=
  ⟨fun g => (g 1 (by decide)).mp,fun g J b => reduccion hn l a b g⟩

#print axioms bastaUno

end Franjas.Cuarta
