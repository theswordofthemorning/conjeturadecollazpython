/- La primera visita física que gana el quinto paso tiene inicio cero,
   incluso para fechas a las que no se ha impuesto ninguna cota. -/
import RestoQuinto
namespace Franjas.Quinto
open Salidas Reinicios AlturaVecinas Capas Plazos Escala
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def Regla (n i : Nat) :=
  21<i ∧ nuevo (iterar i n%6561) ∧ 500*iterar i n≤1013*n

theorem suficiente {n i : Nat} (f : Regla n i) : Visita n i 5 := by
  obtain ⟨a,b,c⟩ := f
  simp only [nuevo,Bool.or_eq_true,beq_iff_eq] at b
  let s := iterar i n/81
  have h : iterar i n=81*s+20 := by unfold s; omega
  exact ⟨i,Nat.le_refl _,5,by omega,32*s+7,by omega,by omega,
    (Cinco.cinco s).trans h.symm⟩

theorem deCero {n h i : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (e : Adelanto n i) :
    ∃ s d, iterar i (n%2^i)=81*s+20 ∧ peso i (n%2^i)=d+4 ∧
      32*s+7<n%2^i ∧ n%2^i≤48*s+11 ∧ 32*3^d<2^i ∧
      ∀ t, iterar 5 (32*s+7+32*3^d*t)=iterar i (n%2^i+2^i*t) := by
  let r := n%2^i
  have q := (residuo hn l).2.1
  obtain ⟨v,_,b,_⟩ := firma hn l a e
  simp only [nuevo,Bool.or_eq_true,beq_iff_eq] at b
  let s := iterar i r/81
  have xr : iterar i r=81*s+20 := by
    have := igual q (Nat.le_of_lt v) (Nat.le_refl i)
    unfold s r
    omega
  have xn : iterar i n=81*(iterar i n/81)+20 := by omega
  have r0 : 0<r := Nat.lt_of_lt_of_le (by decide : 0<1989627)
    (Escala.minimo q (Nat.le_of_lt v))
  have u : n≤48*(iterar i n/81)+11 := by
    apply Nat.le_of_not_lt
    intro m
    exact e.2.1 ⟨i,Nat.le_refl _,4,by omega,_,by omega,m,(Cinco.cuatro _).trans xn.symm⟩
  have y : r≤48*s+11 := by
    have f := Nat.mul_le_mul_left r (show 27*n≤16*iterar i n by omega)
    have g := Nat.mul_le_mul_left 16 (Escala.razon (n:=n) (Nat.le_refl i))
    change 16*(r*iterar i n)≤16*(n*iterar i r) at g
    rw [Nat.mul_left_comm r,Nat.mul_left_comm r 16] at f
    rw [Nat.mul_left_comm 16 n] at g
    have z := Nat.le_trans f g
    rw [←Nat.mul_assoc 27] at z
    have k : 27*r≤16*iterar i r := Nat.le_of_mul_le_mul_left (by
      rw [Nat.mul_comm n (27*r)]; exact z) hn
    omega
  have b := (levantar (n:=n) (i:=21)).2
  rw [show 2^21=2097152 by decide,q,show peso 21 1989627=14 by decide] at b
  have t := pesoCrece (n:=n) (Nat.le_of_lt v)
  rw [(levantar (n:=n) (i:=i)).2] at t
  let d := peso i r-4
  have p : peso i r=d+4 := by unfold d r; omega
  have fac : 3^peso i r=81*3^d := by rw [p,Nat.pow_add,Nat.mul_comm]
  have z : 32*iterar i r<81*r := alturaQuinto hn l a e
  have k : 32*3^d<2^i := by
    have f := pendiente r i
    rw [fac,Nat.mul_assoc] at f
    have g := Nat.mul_lt_mul_of_pos_left z (Nat.two_pow_pos i)
    rw [Nat.mul_left_comm (2^i) 32,Nat.mul_left_comm (2^i) 81] at g
    apply (Nat.mul_lt_mul_right r0).mp
    rw [Nat.mul_assoc]
    omega
  refine ⟨s,d,xr,p,?_,y,k,?_⟩
  · change 32*s+7<r; omega
  intro t
  change iterar 5 _=iterar i (r+2^i*t)
  rw [(alzar i r t).1,xr,fac,show 32*s+7+32*3^d*t=32*(s+3^d*t)+7 by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega,Cinco.cinco,Nat.mul_add,←Nat.mul_assoc]
  omega

#print axioms deCero

theorem primera {n k : Nat} (v : Visita n k 5) (z : ¬Visita n k 4) :
    ∃ i≤k, Adelanto n i := by
  induction k with
  | zero =>
    exact ⟨0,Nat.le_refl _,v,z,by intro j hj; omega⟩
  | succ k ih =>
    by_cases w : Visita n k 5
    · have t : ¬Visita n k 4 := by
        rintro ⟨i,a,x⟩
        exact z ⟨i,by omega,x⟩
      obtain ⟨i,a,x⟩ := ih w t
      exact ⟨i,by omega,x⟩
    refine ⟨k+1,Nat.le_refl _,v,z,?_⟩
    rintro j hj ⟨i,a,x⟩
    exact w ⟨i,by omega,x⟩

theorem equivalenciaQuinto {n h k J : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : k≤h) (z : ¬Visita n k 4) (b : 5≤J) (c : J≤15) :
    (Visita n k J ↔ ∃ i≤k, Regla n i) ∧ (Visita n k J ↔ Afin n k J) := by
  have adelanto (v : Visita n k J) : ∃ i≤k, Adelanto n i := by
    apply primera _ z
    apply (primerasVisitas hn l a).2.mpr
    obtain ⟨i,d,j,q,u,y⟩ := v
    exact ⟨i,d,j,by omega,u,y⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro v
    obtain ⟨i,d,t⟩ := adelanto v
    obtain ⟨f,_,g,w⟩ := firma hn l (Nat.le_trans d a) t
    exact ⟨i,d,f,g,w⟩
  · rintro ⟨i,d,t⟩
    obtain ⟨p,g,j,q,u,y⟩ := suficiente t
    exact ⟨p,by omega,j,by omega,u,y⟩
  · intro v
    obtain ⟨i,d,t⟩ := adelanto v
    have q := (firma hn l (Nat.le_trans d a) t).1
    obtain ⟨s,w,_,_,m,_,p,y⟩ := deCero hn l (Nat.le_trans d a) t
    exact ⟨i,d,5,_,_,b,by omega,by omega,m,
      Nat.mul_pos (by decide : 0<32) (Nat.pow_pos (by decide)),Nat.le_of_lt p,y⟩
  · rintro ⟨i,d,t⟩
    obtain ⟨j,u,p,q,w,y⟩ := fisica t
    have pos : 0<u := by
      by_cases h0 : u=0
      · rw [h0,nula] at y; have := (l.1 i (by omega)).1; omega
      omega
    exact ⟨i,d,j,by omega,u,pos,w,y⟩

#print axioms suficiente
#print axioms equivalenciaQuinto
