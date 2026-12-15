/- Gatas y Ratón. Cobertura física acumulada con el visitante
   restringido por la fecha izquierda. -/
import CapasVisita
namespace Franjas.Capas
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096

theorem modular {d x : Nat} (a : d=4 ∨ d=8) :
    T x%3^d=cambio d (x%3^d) (x%2) := by
  rcases a with rfl|rfl <;> rcases marcha x with ⟨e,h⟩|⟨e,h⟩ <;>
    simp only [cambio,e,Nat.pow_zero,Nat.pow_one,Nat.one_mul] <;> omega

theorem termina {d x n s v : Nat} (ds : d=4 ∨ d=8) (hs : 1≤s)
    (a : corte s (x%3^d) v) (m : 500*x≤v*n) (f : Sin (s+1) n x) : False := by
  simp only [corte,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a
  rcases a with ⟨t,b⟩|⟨e,⟨t,b⟩|⟨t,b⟩⟩
  · have g := Nat.mul_le_mul_right n b
    have r : x%3=2 := by rcases ds with rfl|rfl <;> omega
    have u := f 1 (by omega) ((2*x-1)/3) (by rw [iterar,iterar]; unfold T; split <;> omega)
    omega
  · have g := Nat.mul_le_mul_right n b
    have r : x%27=20 := by rcases ds with rfl|rfl <;> omega
    have u := f 4 (by omega) (16*(x/27)+11) (by rw [cuatro]; omega)
    omega
  · have g := Nat.mul_le_mul_right n b
    have r : x%81=20 := by rcases ds with rfl|rfl <;> omega
    have u := f 5 (by omega) (32*(x/81)+7) (by rw [Cinco.cinco]; omega)
    omega

def Activa (P : Perfil) (n x y p q : Nat) : Prop :=
  ∃ w ∈ P.filas, Figura w.z w.c x y p q ∧ x%3^P.d=w.t ∧ Dentro n x w.r

theorem ubicar {P : Perfil} {z c t n x y p q : Nat} {r : Banda}
    (a : P.filas.any (fun w => abarca w z c t r 0))
    (f : Figura z c x y p q) (b : x%3^P.d=t) (d : Dentro n x r) :
    Activa P n x y p q := by
  simp only [List.any_eq_true,abarca,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a
  obtain ⟨w,hw,⟨⟨⟨⟨⟨hz,hc⟩,ht⟩,l⟩,u⟩,_⟩⟩ := a
  exact ⟨w,hw,by rw [hz,hc]; exact f,b.trans ht.symm,
    Nat.le_trans (Nat.mul_le_mul_right n l) d.1,
    Nat.le_trans d.2 (Nat.mul_le_mul_right n u)⟩

theorem empezar {P : Perfil} {n : Nat} (v : verifica P) (e : n%2097152=1989627) :
    En n 21 (Activa P n) := by
  simp only [verifica,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at v
  let t := n/2097152
  have hn : 1989627+2^21*t=n := by
    have a := Nat.mod_add_div n 2097152
    rw [e] at a
    exact a
  obtain ⟨x,p⟩ := alzar 21 1989627 t
  obtain ⟨y,q⟩ := alzar 21 1989628 t
  rw [hn,show iterar 21 1989627=4537745 by decide +kernel,
        show peso 21 1989627=14 by decide +kernel] at x
  rw [hn,show peso 21 1989627=14 by decide +kernel] at p
  rw [show 1989628+2^21*t=n+1 by omega,
        show iterar 21 1989628=1512583 by decide +kernel,
        show peso 21 1989628=13 by decide +kernel] at y
  rw [show 1989628+2^21*t=n+1 by omega,show peso 21 1989628=13 by decide +kernel] at q
  exact ubicar v.1.2 (by simp [Figura,p,q,x,y]; omega)
    (by rcases v.1.1.1.1.1 with a|a <;> rw [a] <;> omega)
    (by unfold Dentro; dsimp; omega)

theorem paso {P : Perfil} {n x y p q h : Nat} (v : verifica P)
    (hn : 500≤n) (l : Llega n x y p q (h+1)) (s : Activa P n x y p q)
    (a : Sin (P.corto+1) n (T x)) :
    Activa P n (T x) (T y) (p+x%2) (q+y%2) ∧ Cruce n x P.largo := by
  simp only [verifica,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at v
  obtain ⟨⟨⟨⟨⟨ds,hs⟩,_⟩,_⟩,_⟩,t⟩ := v
  obtain ⟨w,hw,f,b,d⟩ := s
  have g := List.all_eq_true.mp t w hw
  simp only [Bool.and_eq_true,decide_eq_true_eq] at g
  have m : Marco n (T x) (T y) := l.1 1 (by omega)
  have f' := (forma g.1.1.1 g.1.1.2 f (marcha x) (marcha y) m).1
  have d' := cubre hn f' (marcha x) m d
  have g' : avanzaFila P w (x%2) := by
    rcases Nat.mod_two_eq_zero_or_one x with u|u <;> rw [u]
    · exact g.1.2
    exact g.2
  have b' := modular (x:=x) ds
  rw [b] at b'
  simp only [avanzaFila,Una.dentroPaso f m,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true] at g'
  rcases g' with (c|c)|⟨e,r⟩
  · exact (imposible hn (sellar hn f' d' c) (avanza l)).elim
  · rw [←b'] at c
    exact (termina ds hs c d'.2 a).elim
  refine ⟨ubicar r f' b' d',?_⟩
  intro j hj u q h
  have rt : Resto P.d (cambio P.d w.t (x%2)) (T x) :=
    ⟨T x/3^P.d,by rw [←b',Nat.mod_add_div]⟩
  exact descarta e hn a rt d'.1 hj h q

def Visita (n k J : Nat) :=
  ∃ i≤k, ∃ j≤min i J, ∃ u, 0<u ∧ u<n ∧ iterar j u=iterar i n

theorem nula (j : Nat) : iterar j 0=0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [(ultimo j 0).1,ih]; rfl

theorem conservar {P : Perfil} {n h k : Nat} (v : verifica P)
    (hn : 0<n) (l : Llega n n (n+1) 0 0 h) (hk : k≤h)
    (no : ¬Visita n k P.corto) (i : Nat) (a : 21≤i) (b : i≤k) :
    En n i (Activa P n) ∧ Sin (P.largo+1) n (iterar i n) := by
  obtain ⟨_,r,_⟩ := residuo hn l
  have d := v
  simp only [verifica,Bool.and_eq_true,decide_eq_true_eq] at d
  have largo := d.1.1.2
  have corto := d.1.1.1.2
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases y : i+1=21
    · rw [y]
      refine ⟨empezar v r,?_⟩
      intro j hj
      exact primeras r (Nat.le_refl 21) j (by omega)
    obtain ⟨s,p⟩ := ih (by omega) (by omega)
    have no' : Sin (P.corto+1) n (T (iterar i n)) := by
      rw [←(ultimo i n).1]
      intro j hj u e
      apply Nat.le_of_not_lt
      intro c
      have pos : 0<u := by
        by_cases e0 : u=0
        · rw [e0,nula] at e
          have := (l.1 (i+1) (by omega)).1
          omega
        omega
      exact no ⟨i+1,b,j,by omega,u,pos,c,e⟩
    have z := Una.desplazar81 l i (by omega)
    rw [show h-i=h-(i+1)+1 by omega] at z
    obtain ⟨s',p'⟩ := paso v (by omega : 500≤n) z s no'
    unfold En
    rw [(ultimo i n).1,(ultimo i (n+1)).1,(ultimo i n).2,(ultimo i (n+1)).2]
    exact ⟨s',pasar p' (fun j hj => p j (by omega))⟩

theorem comparar {P : Perfil} {n h k : Nat} (v : verifica P)
    (hn : 0<n) (l : Llega n n (n+1) 0 0 h) (hk : k≤h) :
    Visita n k P.corto ↔ Visita n k P.largo := by
  constructor
  · rintro ⟨i,a,j,b,u,z⟩
    simp only [verifica,Bool.and_eq_true,decide_eq_true_eq] at v
    have := v.1.1.1.2
    exact ⟨i,a,j,by omega,u,z⟩
  · rintro ⟨i,a,j,b,u,_,c,e⟩
    apply Classical.byContradiction
    intro no
    by_cases y : i≤21
    · have t := primeras (residuo hn l).2.1 y j (by omega) u e
      omega
    have t := (conservar v hn l hk no i (by omega) a).2 j (by omega) u e
    omega

theorem primerasVisitas {n h k : Nat} (hn : 0<n)
    (l : Llega n n (n+1) 0 0 h) (hk : k≤h) :
    (Visita n k 1 ↔ Visita n k 3) ∧ (Visita n k 5 ↔ Visita n k 15) :=
  ⟨comparar tablas.1 hn l hk, comparar tablas.2 hn l hk⟩

#print axioms primerasVisitas
end Franjas.Capas
