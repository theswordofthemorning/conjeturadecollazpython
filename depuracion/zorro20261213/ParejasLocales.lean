/- Visitas puntuales en un origen fijo. El límite de fecha se sustituye
   por una cota de tamaño en la comparación local de dos visitas. -/
import DensidadLocal
import CuarentaSiete
namespace Franjas.Parejas
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Intermedias
set_option maxHeartbeats 2500000

theorem cortas : (List.range 12).all (fun j => (List.range (j+1)).all fun a =>
    decide (0<j → 8*3^a<9*2^j → 8*2^j≤9*3^a →
      (j=8 ∧ a=5) ∨ (j=11 ∧ a=7))) := by decide +kernel

theorem hueco {n x j : Nat} (hn : 2^32≤n) (p : 0<j) (h : j≤11)
    (l : 3*n<2*x) (u : 16*x<27*n)
    (l' : 3*n<2*iterar j x) (u' : 16*iterar j x<27*n) :
    (j=8 ∧ peso j x=5) ∨ (j=11 ∧ peso j x=7) := by
  have ma := pesoMax j x
  have a := Nat.pow_le_pow_right (by decide : 0<3) (by omega : peso j x≤11)
  have b := Nat.pow_le_pow_right (by decide : 0<2) h
  have ab := Nat.mul_le_mul a b
  have v := pendiente x j
  have w := visitante j x
  rw [Nat.mul_add] at w
  have c := Nat.mul_lt_mul_of_pos_left l (Nat.pow_pos (by decide) : 0<3^peso j x)
  have d := Nat.mul_lt_mul_of_pos_left u (Nat.pow_pos (by decide) : 0<3^peso j x)
  have f := Nat.mul_lt_mul_of_pos_left l' (Nat.two_pow_pos j)
  have g := Nat.mul_lt_mul_of_pos_left u' (Nat.two_pow_pos j)
  rw [Nat.mul_left_comm, Nat.mul_left_comm (3^peso j x)] at c d
  rw [Nat.mul_left_comm, Nat.mul_left_comm (2^j)] at f g
  have r : 8*3^peso j x<9*2^j := by
    apply (Nat.mul_lt_mul_right (by omega : 0<n)).mp
    rw [Nat.mul_assoc,Nat.mul_assoc]
    omega
  have s : 8*2^j≤9*3^peso j x := by
    apply Classical.byContradiction
    intro contrario
    have t := Nat.mul_le_mul_right n (show 9*3^peso j x+1≤8*2^j by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc] at t
    omega
  have ht := List.all_eq_true.mp (List.all_eq_true.mp cortas j
    (List.mem_range.mpr (by omega))) (peso j x) (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true ht) p r s

theorem visitas {n j h H : Nat} (hn : 2^32≤n) (l : Llega n n (n+1) 0 0 H)
    (a : 21<j) (b : j+h≤H) (p : 0<h) (s : h≤11)
    (t : ¬Visita n (j+h) 1) (v : Puntual n j) (w : Puntual n (j+h)) :
    h=8 ∨ h=11 := by
  have previo : ¬Visita n j 1 := by
    rintro ⟨k,d,u,q,z,x⟩
    exact t ⟨k,by omega,u,q,z,x⟩
  obtain ⟨_,c,d⟩ := (caracterizacion (by omega) l (by omega) a previo).mp v
  obtain ⟨_,e,f⟩ := (caracterizacion (by omega) l b (by omega) t).mp w
  rw [Umbral.suma] at e f
  rcases hueco hn p s c d e f with u|u <;> omega

-- Una entrada cuenta una vez si tiene antecesora en las once fechas anteriores.
-- Al partir una lista, sólo la primera entrada de la derecha puede perder su par.
def pares : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a::b::xs => (if b≤a+11 then 1 else 0) + pares (b::xs)

theorem corte (u v : List Nat) :
    pares u + pares v ≤ pares (u++v) ∧ pares (u++v) ≤ pares u + pares v + 1 := by
  induction u with
  | nil => simp [pares]
  | cons a u ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp [pares]
      | cons b v =>
        simp only [List.cons_append,List.nil_append,pares]
        split <;> omega
    | cons b u =>
      rw [List.cons_append] at ih
      simp only [List.cons_append,pares]
      omega

-- El primer y el último lugar son obligatorios. k lugares interiores
-- siguen libres. v y p no incluyen aún el último lugar.
def mitad : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, previo, v, p, j =>
    if 2*(p+previo)=v+1 ∧ (j=0 ∨ j=v+1) then 1 else 0
  | k+1, previo, v, p, j =>
    mitad k 0 v p j + mitad k 1 (v+1) (p+previo) j

set_option maxHeartbeats 30000000 in
theorem fronteras :
    mitad 4 1 1 0 0=3 ∧ mitad 9 1 1 0 0=78 ∧ mitad 13 1 1 0 0=1112 ∧
    mitad 13 1 1 0 4=3 ∧ mitad 13 1 1 0 6=80 ∧
    mitad 13 1 1 0 8=525 ∧ mitad 13 1 1 0 10=504 := by decide +kernel

#print axioms fronteras
#print axioms cortas
#print axioms hueco
#print axioms visitas
#print axioms corte
end Franjas.Parejas
