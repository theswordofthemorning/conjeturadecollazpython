/- Gatas y Ratón. Un visitante de un paso sobre todo el prefijo,
   al menos cuatro pasos antes de una fusión bajo el techo 17n/2. -/
import UnaLongitud
namespace Franjas.Una
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3000000

theorem cuatroMas {n x y p q h : Nat} (l : Llega n x y p q h)
    (e : y=3*x+2) (b : 500*x≤532*n) (hn : 500≤n) : 4≤h := by
  have distinto (u v : Nat) (g : v=3*u+2) : T u≠T v := by
    unfold T
    split <;> split <;> omega
  have avance (u v : Nat) (g : v=3*u+2) (a : u<2*n) (m : n≤T u) :
      T v=3*T u+2 ∧ 2*T u=3*u+1 := by
    unfold T at *
    split at m
    · omega
    · split <;> omega
  cases h with
  | zero => have t := l.2.1; simp [iterar] at t; omega
  | succ h =>
    have d := avanza l
    obtain ⟨u,hu⟩ := avance x y e (by omega) (l.1 1 (by omega)).1
    cases h with
    | zero => exact (distinto _ _ e d.2.1).elim
    | succ h =>
      have f := avanza d
      obtain ⟨v,hv⟩ := avance (T x) (T y) u (by omega) (d.1 1 (by omega)).1
      cases h with
      | zero => exact (distinto _ _ u f.2.1).elim
      | succ h =>
        cases h with
        | zero => exact (distinto _ _ v (avanza f).2.1).elim
        | succ h => omega

theorem unPaso (s : Nat) : T (54*s+39) = 81*s+59 := by
  unfold T
  split <;> omega

theorem prefijoUno {n h : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h) :
    ∃ i m b, 29≤i ∧ i+4≤h ∧ Punto81 n i ∧ i<n%2^i ∧
      0<m ∧ 1125*m<1064*(n%2^i) ∧ 0<b ∧ 1125*b<1064*2^i ∧
      b=2*3^(peso i n-1) ∧
      ∀ t, T (m+b*t)=iterar i (n%2^i+2^i*t) := by
  obtain ⟨i,hi,g⟩ := obligada hn l
  have e := (residuo hn l).2.1
  have largo := cuatroMas (desplazar81 l i hi) g.2.1.2.1 g.2.2.1 (by omega)
  let r := n%2^i
  have d : i<r := longitud81 (by omega) l g hi
  have v : 1500*iterar i r < 2128*r := by
    have u := escalar hn (cociente81 (i:=i) (j:=i) l hi (Nat.le_refl _)) g.2.2.1
    unfold r at *
    omega
  have t : iterar i r%81=59 := by
    have a := mismoResto81 (n:=n) (i:=i) (j:=i) e (by have := g.1; omega) (Nat.le_refl _)
    rw [marcaFinal81 g] at a
    exact a
  have p : peso i n=peso i r := (levantarHasta (Nat.le_refl i)).2
  have q : 4≤peso i r := by
    have z := (levantarHasta (n:=n) (i:=21) (j:=21) (by omega)).2
    rw [show 2^21=2097152 by decide,e,show peso 21 1989627=14 by decide +kernel] at z
    have := pesoCrece (n:=n) (by have := g.1; omega : 21≤i)
    omega
  let s := iterar i r / 81
  let a := 3^(peso i r-1)
  have w : 3^peso i r=3*a := by
    calc
      3^peso i r = 3^(1+(peso i r-1)) := by rw [Nat.add_sub_of_le (by omega)]
      _ = 3*a := by rw [Nat.pow_add]
  have m : iterar i r = 81*s+59 := by unfold s; omega
  have b : 1125*(2*a)<1064*2^i := by
    have y := pendiente r i
    rw [w,Nat.mul_assoc] at y
    have z := Nat.mul_lt_mul_of_pos_left v (show 0<2^i by exact Nat.pow_pos (by decide))
    apply (Nat.mul_lt_mul_right (show 0<r by omega)).mp
    rw [Nat.mul_left_comm (2^i) 1500,Nat.mul_left_comm (2^i) 2128] at z
    rw [Nat.mul_assoc,Nat.mul_assoc 2,Nat.mul_assoc 1064]
    omega
  have ha : 0<a := Nat.pow_pos (by decide)
  refine ⟨i,54*s+39,2*a,g.1,by omega,g,d,by omega,?_,by omega,b,?_,?_⟩
  · change 1125*(54*s+39)<1064*r
    omega
  · rw [p]
  · intro u
    change T _=iterar i (r+2^i*u)
    let j := 3^(peso i r-4)
    have paso1 : a=27*j := by
      unfold a j
      rw [show peso i r-1=3+(peso i r-4) by omega,Nat.pow_add]
    rw [(alzar i r u).1,w,m,paso1,show 54*s+39+2*(27*j)*u=54*(s+j*u)+39 by
      rw [Nat.mul_add,Nat.mul_assoc 2,Nat.mul_assoc 27]; omega,unPaso]
    rw [Nat.mul_add,Nat.mul_assoc 3,Nat.mul_assoc 27]
    omega

theorem cierra {n x y p q h : Nat} (l : Llega n x y p q h)
    (e : y=3*x+2) (b : 500*x≤532*n) (hn : 500≤n) :
    iterar 4 x = iterar 4 y := by
  have a := cuatroMas l e b hn
  have m1 := l.1 1 (by omega)
  have m2 := l.1 2 (by omega)
  have m3 := l.1 3 (by omega)
  have m4 := l.1 4 (by omega)
  let u := T x
  let v := T y
  let w := T u
  let z := T v
  change Marco n u v at m1
  change Marco n w z at m2
  change Marco n (T w) (T z) at m3
  change Marco n (T (T w)) (T (T z)) at m4
  unfold Marco at m1 m2 m3 m4
  have m0 := l.1 0 (by omega)
  change Marco n x y at m0
  have a0 := m0.1
  have impar (r s : Nat) (v : s=3*r+2) (w : r<2*n) (u : n≤T r) :
      T s = 3*T r+2 ∧ 2*T r=3*r+1 := by
    rcases marcha r with ⟨_,j⟩|⟨j,k⟩
    · omega
    rcases marcha s with ⟨m,_⟩|⟨_,m⟩ <;> omega
  have s : v=3*u+2 ∧ 2*u=3*x+1 := impar _ _ e (by omega) m1.1
  have t : z=3*w+2 ∧ 2*w=3*u+1 := impar _ _ s.1 (by omega) m2.1
  have zpar : z%2=0 ∧ z=2*T z := by
    rcases marcha z with ⟨a,b⟩|⟨a,b⟩ <;> omega
  have wpar : w=2*T w := by
    rcases marcha w with ⟨a,b⟩|⟨a,b⟩ <;> omega
  have d : T z=3*T w+1 := by omega
  change T (T w)=T (T z)
  rcases marcha (T w) with ⟨a,b⟩|⟨a,b⟩
  · omega
  rcases marcha (T z) with ⟨c,f⟩|⟨c,f⟩ <;> omega

theorem primera {n h : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (f : ∀ j<h, iterar j n ≠ iterar j (n+1)) :
    ∃ i m b, 29≤i ∧ i+4=h ∧ Punto81 n i ∧ i<n%2^i ∧
      0<m ∧ 1125*m<1064*(n%2^i) ∧ 0<b ∧ 1125*b<1064*2^i ∧
      b=2*3^(peso i n-1) ∧
      ∀ t, T (m+b*t)=iterar i (n%2^i+2^i*t) := by
  obtain ⟨i,m,b,a,d,g,u⟩ := prefijoUno hn l
  have z := (residuo hn l).2.1
  have y := cierra (desplazar81 l i (by omega)) g.2.1.2.1 g.2.2.1 (by omega)
  refine ⟨i,m,b,a,?_,g,u⟩
  have r : ¬i+4<h := fun e => f _ e (by rw [sumar,sumar]; exact y)
  omega

#print axioms primera

#print axioms cuatroMas
#print axioms prefijoUno
end Franjas.Una
