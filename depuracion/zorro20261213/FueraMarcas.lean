/- Tritonas. La salida de la fila de catorce pasos puede permanecer
   fuera de la forma afín y de la fusión aun con dos relojes libres. -/
import Intercambios
namespace FueraMarcas
open Salidas QuinceMenos Intercambios
set_option maxHeartbeats 2500000

theorem fila (t : Nat) :
    iterar 14 (11260+16384*t) = 3*(4510+6561*t)+2 ∧
    iterar 14 (3*(11260+16384*t)+2) = 4510+6561*t := by
  have a := afin (k:=14) (r:=11260) (s:=9) (x:=13532) (by decide +kernel) 1 t
  have b := afin (k:=14) (r:=33782) (s:=7) (x:=4510) (by decide +kernel) 3 t
  change iterar 14 (11260+16384*t)=13532+19683*t at a
  change iterar 14 (33782+49152*t)=4510+6561*t at b
  rw [a,show 3*(11260+16384*t)+2=33782+49152*t by omega,b]
  omega

theorem fisica (u : Nat) :
    P (27644+49152*u) ↔ P (11071+19683*u) := by
  have e := intercambia (fila (1+3*u)).1 (fila (1+3*u)).2
  rwa [show 27644+49152*u=11260+16384*(1+3*u) by omega,
       show 11071+19683*u=4510+6561*(1+3*u) by omega]

def Forma (x y : Nat) := x=y ∨ y=3*x+2 ∨ x=3*y+2

theorem mitad (j t : Nat) : iterar j (2^j*t) = t := by
  induction j generalizing t with
  | zero => simp [iterar]
  | succ j ih =>
    rw [iterar,Nat.pow_succ',Nat.mul_assoc,paso (2^j*t) (.inl rfl),ih]

theorem derecha {j t : Nat} (h : (2^j*t)%3=1) :
    ∃ c, 3≤c ∧ c%3=0 ∧ (c%8=1 ∨ c%8=3) ∧
      ((t%3=2 ∧ iterar j (3*(2^j*t)+2)=c*t+1) ∨
       (t%3=1 ∧ iterar j (3*(2^j*t)+2)=c*t+2 ∧ (j=0 ∨ 9 ∣ c))) := by
  induction j generalizing t with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul,iterar] at h ⊢
    exact ⟨3,by decide,by decide,by decide,Or.inr ⟨h,rfl,Or.inl trivial⟩⟩
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at h
    obtain ⟨c,b,d,m,e⟩ := ih h
    rw [Nat.pow_succ,Nat.mul_assoc,sumar]
    change ∃ c, 3≤c ∧ c%3=0 ∧ (c%8=1 ∨ c%8=3) ∧
      ((t%3=2 ∧ T (iterar j (3*(2^j*(2*t))+2))=c*t+1) ∨
       (t%3=1 ∧ T (iterar j (3*(2^j*(2*t))+2))=c*t+2 ∧ (j+1=0 ∨ 9 ∣ c)))
    rcases e with ⟨a,g⟩|⟨a,g,_⟩
    · refine ⟨3*c,by omega,by omega,by omega,Or.inr ⟨by omega,?_,by omega⟩⟩
      rw [g,Nat.mul_left_comm c 2, Nat.mul_assoc 3]
      unfold T
      split <;> omega
    · refine ⟨c,b,d,m,Or.inl ⟨by omega,?_⟩⟩
      rw [g,Nat.mul_left_comm c 2]
      unfold T
      split <;> omega

theorem parPos {d : Nat} (hd : 0<d) :
    2^d%2=0 ∧ 2^d%3≠0 ∧ (2^d≤4 ∨ 2^d%8=0) := by
  have f : ∀ k : Nat, 2^k%3≠0 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ']; omega
  have a : 2 ∣ 2^d := Nat.pow_dvd_pow 2 hd
  refine ⟨by omega,f d,?_⟩
  by_cases h : 3≤d
  · have : 8 ∣ 2^d := Nat.pow_dvd_pow 2 h
    omega
  have : d=1 ∨ d=2 := by omega
  rcases this with rfl|rfl <;> decide

theorem divide {t f g b : Nat} (e : f*t=g*t+b) : t ∣ b := by
  rw [show b=f*t-g*t by omega]
  exact Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)

theorem viejo {c t d y : Nat} (ht : 0<t) (hd : 0<d)
    (b : 3≤c) (u : c%3=0) (m : c%8=1 ∨ c%8=3)
    (e : (t%3=2 ∧ y=c*t+1) ∨ (t%3=1 ∧ y=c*t+2 ∧ 9 ∣ c)) :
    ¬Forma (2^d*t) y := by
  have a := parPos hd
  have h : c*t%3=0 := by rw [Nat.mul_mod,u]; simp
  rintro (g|g|g)
  · rcases e with ⟨k,rfl⟩|⟨k,rfl,_⟩
    · have := Nat.le_of_dvd (by decide : 0<1) (divide g)
      omega
    · have := Nat.le_of_dvd (by decide : 0<2) (divide g)
      rw [show t=1 by omega, Nat.mul_one,Nat.mul_one] at g
      omega
  · rcases e with ⟨_,rfl⟩|⟨_,rfl,w⟩
    · omega
    · have f := Nat.eq_of_mul_eq_mul_right ht
        (show c*t=3*2^d*t by rw [Nat.mul_assoc]; omega)
      omega
  · rcases e with ⟨k,rfl⟩|⟨k,rfl,_⟩
    · have g' : 2^d*t=3*c*t+5 := by rw [Nat.mul_assoc]; omega
      have z := divide g'
      have := Nat.le_of_dvd (by decide : 0<5) z
      have : t=5 := by
        by_cases q : t=2
        · subst t; omega
        omega
      rw [this] at g'
      omega
    · have g' : 2^d*t=3*c*t+8 := by rw [Nat.mul_assoc]; omega
      have z := divide g'
      have := Nat.le_of_dvd (by decide : 0<8) z
      have : t=1 ∨ t=4 := by
        by_cases q : t=7
        · subst t; omega
        omega
      rcases this with rfl|rfl <;> omega

theorem posterior {j t x : Nat} (h : (2^j*t)%3=1) (le : x≤t)
    (dif : j=0 → x<t) : ¬Forma x (iterar j (3*(2^j*t)+2)) := by
  obtain ⟨c,b,_,_,e⟩ := derecha h
  have grande : 3*t≤c*t := Nat.mul_le_mul_right _ b
  unfold Forma
  rcases e with ⟨k,g⟩|⟨k,g,d⟩
  · have l : c=3 ∨ 4*t ≤ c*t := by
      by_cases q : c=3
      · exact Or.inl q
      exact Or.inr (Nat.mul_le_mul_right _ (by omega))
    rcases l with rfl|l <;> omega
  rcases d with rfl|d
  · have := dif rfl
    omega
  have l : 9*t≤c*t := Nat.mul_le_mul_right _ (by omega)
  omega

theorem sinReunion {h y i j : Nat} (p : y%3=1) (m : 2^h ∣ y)
    (a : i≤h) (b : j≤h) (f : 0<i ∨ 0<j) :
    ¬Forma (iterar i y) (iterar j (3*y+2)) := by
  by_cases v : i<j
  · obtain ⟨t,rfl⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 b) m
    have ht : 0<t := Nat.pos_of_ne_zero (by intro e; subst t; simp at p)
    obtain ⟨c,g,u,k,e⟩ := derecha p
    have z : iterar i (2^j*t) = 2^(j-i)*t := by
      rw [←mitad i (2^(j-i)*t), ←Nat.mul_assoc, ←Nat.pow_add,
        Nat.add_sub_of_le (Nat.le_of_lt v)]
    rw [z]
    apply viejo ht (by omega) g u k
    rcases e with h|⟨a,d,l⟩
    · exact Or.inl h
    exact Or.inr ⟨a,d,l.resolve_left (by omega)⟩
  obtain ⟨t,rfl⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 a) m
  have ht : 0<t := Nat.pos_of_ne_zero (by intro e; subst t; simp at p)
  rw [mitad]
  have e : 2^i*t=2^j*(2^(i-j)*t) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le (by omega : j≤i)]
  rw [e] at p ⊢
  have w : t≤2^(i-j)*t := Nat.le_mul_of_pos_left t (Nat.pow_pos (by decide))
  apply posterior p w
  intro q
  subst j
  have d : 2^0<2^(i-0) := Nat.pow_lt_pow_right (by decide) (by omega)
  simpa using Nat.mul_lt_mul_of_pos_right d ht


theorem levantar (h k : Nat) : ∃ u, k≤u ∧ 2^h ∣ 11071+19683*u := by
  induction h with
  | zero => exact ⟨k,by omega,by simp⟩
  | succ h ih =>
    obtain ⟨u,g,t,e⟩ := ih
    by_cases a : t%2=0
    · refine ⟨u,g,t/2,?_⟩
      rw [e,Nat.pow_succ,Nat.mul_assoc,show 2*(t/2)=t by omega]
    refine ⟨u+2^h,Nat.le_trans g (Nat.le_add_right _ _),(t+19683)/2,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc,show 2*((t+19683)/2)=t+19683 by omega,
        Nat.mul_add (2^h),←e,Nat.mul_comm (2^h) 19683]
    omega

theorem arbitrario (h k : Nat) :
    ∃ x y, k<x ∧ x%12=8 ∧ y%12=4 ∧
      iterar 14 x=3*y+2 ∧ iterar 14 (3*x+2)=y ∧
      ∀ i≤h, ∀ j≤h, (0<i ∨ 0<j) →
        ¬Forma (iterar i y) (iterar j (3*y+2)) := by
  obtain ⟨u,a,b⟩ := levantar (h+2) k
  have d : 4 ∣ 11071+19683*u := Nat.dvd_trans
    (Nat.pow_dvd_pow 2 (by omega : 2≤h+2)) b
  refine ⟨11260+16384*(1+3*u),4510+6561*(1+3*u),by omega,by omega,by omega,
    (fila _).1,(fila _).2,?_⟩
  intro i hi j hj f
  rw [show 4510+6561*(1+3*u)=11071+19683*u by omega]
  exact sinReunion (by omega) b (by omega) (by omega) f


theorem periodo (k : Nat) :
    (2^(10242+13122*k))%19683 = 11071 := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [Nat.mul_succ, ←Nat.add_assoc, Nat.pow_add, Nat.mul_mod, ih,
        show 2^13122%19683=1 by decide +kernel]

theorem ciclo (j : Nat) : iterar j 1=1 ∨ iterar j 1=2 := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rw [sumar]
    rcases ih with h|h <;> rw [h] <;> decide

theorem potencia {h i j : Nat} (hg : 2≤h) (p : 2^h%3=1)
    (b : j≤h) (f : 0<i ∨ 0<j) :
    ¬Forma (iterar i (2^h)) (iterar j (3*2^h+2)) := by
  by_cases a : i≤h
  · exact sinReunion p (Nat.dvd_refl _) a b f
  have e : iterar h (2^h)=1 := by simpa using mitad h 1
  have g : iterar (h-1) (2^h)=2 := by
    have m := mitad (h-1) 2
    rwa [←Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1≤h)] at m
  have u : iterar i (2^h)=1 ∨ iterar i (2^h)=2 := by
    have t := ciclo (i-h)
    rwa [←e, ←sumar, Nat.add_sub_of_le (by omega : h≤i), e] at t
  rcases u with u|u
  · rw [u.trans e.symm]
    exact sinReunion p (Nat.dvd_refl _) (Nat.le_refl _) b (by omega)
  · rw [u.trans g.symm]
    exact sinReunion (i:=h-1) p (Nat.dvd_refl _) (by omega) b (by omega)

theorem familia (k : Nat) :
    let h := 10242+13122*k
    ∃ x, x%12=8 ∧ iterar 14 x=3*2^h+2 ∧ iterar 14 (3*x+2)=2^h ∧
      ∀ i, ∀ j≤h, (0<i ∨ 0<j) →
        ¬Forma (iterar i (2^h)) (iterar j (3*2^h+2)) := by
  let h := 10242+13122*k
  let u := 2^h/19683
  have z : 2^h%19683=11071 := periodo k
  have e : 4510+6561*(1+3*u)=2^h := by unfold u; omega
  have g := fila (1+3*u)
  rw [e] at g
  exact ⟨11260+16384*(1+3*u),by omega,g.1,g.2,fun _ _ hj f =>
    potencia (h:=h) (by unfold h; omega) (by omega) hj f⟩

#print axioms fila
#print axioms fisica
#print axioms sinReunion
#print axioms arbitrario
#print axioms familia
end FueraMarcas
