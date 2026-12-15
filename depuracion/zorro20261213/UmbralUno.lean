/- Gatas y Ratón. La visita de uno y el levantamiento inicial. -/
import MargenVisita
namespace Franjas.Umbral
open Salidas Reinicios AlturaVecinas Capas Plazos Escala
set_option maxHeartbeats 5000000

def Primera (n i : Nat) := Visita n i 1 ∧ ∀ j<i, ¬Visita n j 1

theorem datos {n h i : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (e : Primera n i) :
    21<i ∧ iterar i n%3=2 ∧ 2*iterar i n<3*n := by
  obtain ⟨⟨j,b,k,c,u,pos,d,v⟩,f⟩ := e
  have ji : j=i := Nat.le_antisymm b (Nat.le_of_not_lt fun t =>
    f j t ⟨j,Nat.le_refl _,k,c,u,pos,d,v⟩)
  subst j
  have t := (l.1 i a).1
  have g : 21<i := Nat.lt_of_not_ge fun w =>
    Nat.not_le_of_gt d (primeras (residuo hn l).2.1 w k (by omega) u v)
  have r : k=1 := by
    by_cases z : k=0
    · subst k; rw [iterar] at v; omega
    omega
  subst k
  rw [iterar,iterar] at v
  unfold T at v
  split at v <;> omega

def Linea (n i m b : Nat) :=
  0<m ∧ 0<b ∧ b<2^i ∧ b=2*3^(peso i n-1) ∧
  3*m+1=2*iterar i (n%2^i) ∧ 3*m+1<3*(n%2^i)+i ∧
  (3*(n%2^i)-i)*(2^i*m)≤3*(n%2^i)*(b*(n%2^i)) ∧
  ∀ t, iterar 1 (m+b*t)=iterar i (n%2^i+2^i*t)

theorem linea {n h i : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (e : Primera n i) :
    ∃ m b, Linea n i m b := by
  obtain ⟨hi,t,c⟩ := datos hn l a e
  have r := (residuo hn l).2.1
  have p : 14≤peso i n := by
    have f := (levantar (n:=n) (i:=21)).2
    rw [show 2^21=2097152 by decide,r,show peso 21 1989627=14 by decide] at f
    have := pesoCrece (n:=n) (by omega : 21≤i)
    omega
  let d := peso i n-1
  have fac : 3^peso i n=3*3^d := by
    rw [←Nat.pow_succ', show d.succ=peso i n by unfold d; omega]
  let s := iterar i (n%2^i)/3
  have x : iterar i (n%2^i)=3*s+2 := by
    have y := levantar (n:=n) (i:=i)
    rw [fac,Nat.mul_assoc] at y
    unfold s; omega
  have sb : 2*3^d < 2^i := by
    have u := Nat.mul_le_mul_left 2 (pendiente n i)
    rw [fac] at u
    have v := Nat.mul_lt_mul_of_pos_left c (Nat.two_pow_pos i)
    apply (Nat.mul_lt_mul_right hn).mp
    rw [show 2*(3*3^d*n)=3*(2*3^d*n) by ac_rfl,Nat.mul_left_comm 2 (2^i)] at u
    rw [show 2^i*(3*n)=3*(2^i*n) by ac_rfl] at v
    omega
  refine ⟨2*s+1,2*3^d,by omega,Nat.mul_pos (by decide) (Nat.pow_pos (by decide)),
    sb,rfl,by omega,?_,?_,?_⟩
  · have q := Una.cociente81 l a (Nat.le_refl _)
    have v := Nat.mul_lt_mul_of_pos_left c (by omega : 0<3*(n%2^i)+i)
    apply (Nat.mul_lt_mul_left (show 0<3*n by omega)).mp
    rw [show 3*(2*s+1)+1=2*iterar i (n%2^i) by omega,Nat.mul_left_comm (3*n) 2,
      Nat.mul_comm (3*n) (3*(n%2^i)+i)]
    rw [Nat.mul_left_comm _ 2] at v
    omega
  · have z := costo (fun j (u : j≤i) => suelo hn u (l.1 j (by omega)).1)
    rw [←(levantar (n:=n) (i:=i)).2,fac] at z
    exact barato (W:=2) (D:=3) (by ac_rfl) (by decide) z (by omega)
  intro v
  rw [(alzar i (n%2^i) v).1,x,←(levantar (n:=n) (i:=i)).2,fac,
    show 2*s+1+2*3^d*v=2*(s+3^d*v)+1 by rw [Nat.mul_add,←Nat.mul_assoc]; omega,
    Simultanea.uno,Nat.mul_add,←Nat.mul_assoc]
  omega


theorem exacto {n h i m b : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (e : Primera n i) (f : Linea n i m b) :
    Afin n i 1 ↔ m<n%2^i := by
  obtain ⟨hi,_,_⟩ := datos hn l a e
  obtain ⟨p,u,d,_,x,_,_,g⟩ := f
  constructor
  · rintro ⟨k,s,c⟩
    obtain ⟨j,w,b',j1,jk,w0,w1,_,g',h⟩ := c
    have ki : k=i := by
      apply Nat.le_antisymm s
      apply Nat.le_of_not_lt
      intro y
      apply e.2 k y
      have v := h (n/2^k)
      rw [Nat.mod_add_div] at v
      have := Nat.mul_le_mul_right (n/2^k) g'
      have eq := Nat.mod_add_div n (2^k)
      exact ⟨k,Nat.le_refl _,j,by omega,_,by omega,by omega,v⟩
    subst k
    have v := h 0
    simp only [Nat.mul_zero,Nat.add_zero] at v
    have z := suelo hn (Nat.le_refl i) (l.1 i a).1
    have q : j=1 := by
      by_cases s : j=0
      · subst j; rw [iterar] at v; omega
      omega
    subst j
    rw [iterar,iterar] at v
    unfold T at v
    split at v <;> omega
  intro h
  exact ⟨i,Nat.le_refl _,1,m,b,Nat.le_refl _,by omega,p,h,u,by omega,g⟩

-- La interfaz entera de Ocelotas, con el umbral en dos.
def Separacion :=
  ∀ k q : Nat, 2≤k → 2^k≤2*3^q → 3^q<2^k → 3^q≤(2^k-3^q)*k^14

theorem separarDos (rh : Separacion) {k q : Nat} (u : 2≤k) (v : 3^q<2^k) :
    (k^14+1)*3^q≤k^14*2^k := by
  have r : 3^q≤(2^k-3^q)*k^14 := by
    by_cases y : 2^k≤2*3^q
    · exact rh k q u y v
    have z : 0<k^14 := Nat.pow_pos (by omega)
    have w := Nat.mul_le_mul_left (2^k-3^q) z
    rw [Nat.mul_one] at w
    omega
  have pos : 0<3^q := Nat.pow_pos (by decide)
  rw [Nat.mul_comm _ (k^14),Nat.mul_sub] at r
  rw [Nat.add_mul,Nat.one_mul]; omega

set_option exponentiation.threshold 512 in
theorem grande {i : Nat} (h : 384≤i) : (i^14+1)*i<2^i := by
  suffices 2*i^15<2^i by
    have d : 1≤i^14 := Nat.pow_pos (by omega)
    have y := Nat.mul_le_mul_right i d
    rw [Nat.one_mul] at y
    rw [Nat.pow_succ] at this
    rw [Nat.add_mul,Nat.one_mul]
    omega
  induction i with
  | zero => omega
  | succ k ih =>
    by_cases eq : k+1=384
    · rw [eq]; decide
    have := ih (by omega)
    have a := Nat.pow_le_pow_left (by omega : 32*(k+1)≤33*k) 15
    rw [Nat.mul_pow,Nat.mul_pow] at a
    rw [Nat.pow_succ 2 k]
    omega


theorem sinCero (rh : Separacion) {n h i m b : Nat} (hn : 0<n)
    (l : Llega n n (n+1) 0 0 h) (a : i≤h) (e : Primera n i) (f : Linea n i m b) :
    (∀ t, 0<t → m+b*t<n%2^i+2^i*t) ∧
    (¬Afin n i 1 → 1617916032<i ∧ 3*(n%2^i)≤((i-1)^14+1)*i) := by
  have hi := (datos hn l a e).1
  have g := exacto hn l a e f
  obtain ⟨_,_,d,eq,_,x,y,_⟩ := f
  by_cases disponible : Afin n i 1
  · have := g.mp disponible
    exact ⟨fun t _ => by have := Nat.mul_le_mul_right t (Nat.le_of_lt d); omega,
      fun h => (h disponible).elim⟩
  have z : 1617916032<i := Nat.lt_of_not_ge fun k =>
    disponible ((equivalencia hn l a k (by decide)).mpr e.1)
  have escala : ((i-1)^14+1)*b≤(i-1)^14*2^i := by
    have u : 2^i=2*2^(i-1) := by rw [←Nat.pow_succ', show (i-1).succ=i by omega]
    rw [eq,u,Nat.mul_left_comm _ 2,Nat.mul_left_comm _ 2]
    exact Nat.mul_le_mul_left _ (separarDos rh (by omega) (by omega))
  have r : 3*(n%2^i)≤((i-1)^14+1)*i := Nat.le_of_not_lt fun t =>
    disponible (g.mpr (Escala.margen escala y (Nat.two_pow_pos _) t).1)
  refine ⟨?_,fun _ => ⟨z,r⟩⟩
  have t := Nat.mul_le_mul_right i (Nat.add_le_add_right
    (Nat.pow_le_pow_left (Nat.sub_le i 1) 14) 1)
  have s := Nat.lt_of_le_of_lt t (grande (by omega))
  have brecha : i<2^i-b := by
    rw [Nat.add_mul,Nat.one_mul] at escala
    have w := Nat.mul_le_mul_left ((i-1)^14) (Nat.le_of_lt d)
    have aux : 2^i≤((i-1)^14+1)*(2^i-b) := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_sub]; omega
    exact Nat.lt_of_not_ge fun le =>
      Nat.not_le_of_gt s (Nat.le_trans aux (Nat.mul_le_mul_left _ le))
  intro t ht
  have f := Nat.mul_le_mul_left (2^i-b) ht
  rw [Nat.mul_one,Nat.sub_mul] at f
  have h := Nat.mul_le_mul_right t (Nat.le_of_lt d)
  omega

theorem fase (rh : Separacion) {n h i : Nat} (hn : 0<n)
    (l : Llega n n (n+1) 0 0 h) (a : i≤h) (e : Primera n i)
    (u : 384≤i) (t : 2^i≤n) :
    2^i<3^peso i n ∧ 2*3^peso i n<3*2^i := by
  have g := (datos hn l a e).2.2
  have p := pendiente n i
  have sup : 2*3^peso i n<3*2^i := by
    apply (Nat.mul_lt_mul_right hn).mp
    have h := Nat.mul_lt_mul_of_pos_left g (Nat.two_pow_pos i)
    rw [Nat.mul_left_comm _ 2,Nat.mul_left_comm _ 3] at h
    rw [Nat.mul_assoc,Nat.mul_assoc 3]
    omega
  refine ⟨Nat.lt_of_not_ge fun w => ?_,sup⟩
  have f : 3^peso i n<2^i := by
    have impar : 3^peso i n%2=1 := by rw [Nat.pow_mod]; simp
    have par : 2^i%2=0 := by
      rw [show 2^i=2*2^(i-1) by rw [←Nat.pow_succ',show (i-1).succ=i by omega]]; omega
    omega
  have sep := separarDos rh (by omega) f
  have piso := costo (r:=n) (i:=i) (fun k hk => (l.1 k (by omega)).1)
  have bas := (l.1 i a).1
  have v := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (2^i) bas)) piso
  have z := grande u
  have j := Escala.margen sep v (Nat.two_pow_pos i) (by omega)
  omega

#print axioms linea
#print axioms exacto
#print axioms sinCero
#print axioms fase

end Franjas.Umbral
