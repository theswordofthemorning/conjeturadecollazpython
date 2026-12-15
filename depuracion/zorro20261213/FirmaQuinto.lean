/- Gatas y Ratón. Dos restos para la primera visita de cinco pasos
   cuando no hubo visita de hasta cuatro en el mismo corte. -/
import Levantamientos
namespace Franjas.Quinto
open Salidas Reinicios AlturaVecinas Capas
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def nuevo (t : Nat) : Bool := t==4070 || t==4232

def arista (w : Casilla) (a : Nat) : Bool :=
  let z := indice w.z w.c a
  let c := distancia w.z w.c a
  let t := cambio 8 w.t a
  let r := mover z a w.r
  Una.fuera w.z w.c a || tapa z c r || corte 1 t r.2 ||
    (t%27==20 && r.2≤843) || seguro 5 5 8 t r.1 a ||
    (z==1 && c==6 && nuevo t && r.2≤1013)

def control (w : Casilla) : Bool :=
  w.z≤4 && 0<w.c && !nuevo w.t && arista w 0 && arista w 1

set_option maxHeartbeats 100000000 in
theorem filas : filas5.all control := by decide +kernel

def Salida (n x y p q : Nat) :=
  Figura 1 6 x y p q ∧ nuevo (x%6561) ∧ 500*x≤1013*n

theorem pasoFinal {n x y p q h : Nat} (hn : 500≤n)
    (l : Llega n x y p q (h+1)) (s : Activa quince n x y p q)
    (ant : Sin 5 n x) (corta : Sin 5 n (T x)) (larga : ¬Sin 6 n (T x)) :
    Salida n (T x) (T y) (p+x%2) (q+y%2) := by
  obtain ⟨w,hw,f,b,d⟩ := s
  have g := List.all_eq_true.mp filas w hw
  simp only [control,Bool.and_eq_true,decide_eq_true_eq] at g
  have m : Marco n (T x) (T y) := l.1 1 (by omega)
  have f' := (forma g.1.1.1.1 g.1.1.1.2 f (marcha x) (marcha y) m).1
  have d' := cubre hn f' (marcha _) m d
  have a : arista w (x%2) := by
    rcases Nat.mod_two_eq_zero_or_one x with u|u <;> rw [u]
    · exact g.1.2
    exact g.2
  have b' := modular (x:=x) (Or.inr rfl : 8=4 ∨ 8=8)
  change x%3^8=w.t at b
  rw [b] at b'
  simp only [arista,Una.dentroPaso f m,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at a
  rcases a with (((c|c)|c)|c)|c
  · exact (imposible hn (sellar hn f' d' c) (avanza l)).elim
  · rw [←b'] at c
    exact (termina (Or.inr rfl) (by decide : 1≤1) c d'.2
      (fun j hj => corta j (by omega))).elim
  · rw [←b'] at c
    have v := Nat.mul_le_mul_right n c.2
    have t : T x%27=20 := by have := c.1; omega
    have u := corta 4 (by decide) (16*(T x/27)+11) (by rw [cuatro]; omega)
    have := d'.2
    omega
  · exfalso
    apply larga
    apply Capas.pasar _ ant
    intro j hj u e v
    have rt : Resto 8 (cambio 8 w.t (x%2)) (T x) :=
      ⟨T x/3^8,by rw [←b',Nat.mod_add_div]⟩
    exact descarta c hn corta rt d'.1 hj v e
  · rcases c with ⟨⟨⟨j,k⟩,t⟩,v⟩
    refine ⟨by rw [←j,←k]; exact f',?_,Nat.le_trans d'.2 (Nat.mul_le_mul_right n v)⟩
    rw [←b'] at t
    exact t

#print axioms filas
#print axioms pasoFinal

def Adelanto (n i : Nat) :=
  Visita n i 5 ∧ (¬Visita n i 4) ∧ ∀ k<i, ¬Visita n k 5

theorem activa {n h i j : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (e : Adelanto n i) (p : 21≤j) (q : j<i) :
    En n j (Activa quince n) ∧ Sin 16 n (iterar j n) :=
  conservar tablas.2 hn l (by omega : j≤h) (e.2.2 j q) j p (Nat.le_refl _)

theorem firma {n h i : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (e : Adelanto n i) : 21<i ∧ En n i (Salida n) := by
  have r := (residuo hn l).2.1
  obtain ⟨k,b,j,c,u,w,d,f⟩ := e.1
  have z : k=i := by
    by_cases o : k<i
    · exact (e.2.2 k o ⟨k,Nat.le_refl _,j,c,u,w,d,f⟩).elim
    omega
  subst k
  have t : 21<i := by
    apply Nat.lt_of_not_ge
    intro o
    have := primeras r o j (by omega) u f
    omega
  refine ⟨t,?_⟩
  have y : ¬Sin 6 n (iterar i n) := fun s => (Nat.not_le_of_lt d) (s j (by omega) u f)
  have x : Sin 5 n (iterar i n) := by
    intro j hj u hu
    apply Nat.le_of_not_lt
    intro v
    have pos : 0<u := by
      by_cases m : u=0
      · rw [m,nula] at hu; have := (l.1 i a).1; omega
      omega
    exact e.2.1 ⟨i,Nat.le_refl _,j,by omega,u,pos,v,hu⟩
  cases i with
  | zero => omega
  | succ i =>
    have g := activa hn l a e (by omega : 21≤i) (by omega)
    have p := Una.desplazar81 l i (by omega)
    rw [show h-i=h-(i+1)+1 by omega] at p
    unfold En
    rw [(ultimo i n).1,(ultimo i (n+1)).1,(ultimo i n).2,(ultimo i (n+1)).2]
    rw [(ultimo i n).1] at x y
    exact pasoFinal (by omega) p g.1 (fun j hj => g.2 j (by omega)) x y

theorem sinFirma {n h i j : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (e : Adelanto n i) (p : 21≤j) (q : j<i) :
    ¬nuevo (iterar j n%6561) := by
  obtain ⟨w,hw,_,u,_⟩ := (activa hn l a e p q).1
  have g := List.all_eq_true.mp filas w hw
  simp only [control,Bool.and_eq_true] at g
  change iterar j n%6561=w.t at u
  rw [u]
  simpa using g.1.1.2

#print axioms firma
#print axioms sinFirma
