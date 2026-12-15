/- Una misma fase durante toda la palabra. Las aperturas se numeran
   de 1 a 15. Los cierres se representan por una condición decreciente. -/
import Itinerarios

namespace Franjas.FaseConstante
open Itinerarios
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1000000

def umbral (pisos : List Nat) : Nat := pisos.foldr Nat.max 0

theorem admitir (p : List Nat) (j : Nat) :
    umbral p ≤ j ↔ ∀ i ∈ p, i ≤ j := by
  induction p with
  | nil => simp [umbral]
  | cons a t h =>
    change max a (umbral t) ≤ j ↔ _
    rw [Nat.max_le, h]
    simp

theorem activo (p : List Nat) : umbral p = 0 ∨ umbral p ∈ p := by
  induction p with
  | nil => exact Or.inl rfl
  | cons a t h =>
    change max a (umbral t) = 0 ∨ max a (umbral t) ∈ a :: t
    by_cases u : umbral t ≤ a
    · rw [Nat.max_eq_left u]
      exact Or.inr (List.mem_cons_self ..)
    · rw [Nat.max_eq_right (by omega : a ≤ umbral t)]
      exact h.imp_right (fun q => List.mem_cons_of_mem _ q)

def Paga (p : List Nat) (techo : Nat → Prop) (j : Nat) :=
  techo j ∧ (∀ i ∈ p, i ≤ j) ∧ (j = 0 ∨ j ∈ p)

theorem primero {p : List Nat} {techo : Nat → Prop} {j : Nat}
    (d : ∀ a b, a ≤ b → techo b → techo a)
    (b : techo j) (u : ∀ i ∈ p, i ≤ j) :
    Paga p techo (umbral p) := by
  exact ⟨d _ _ ((admitir p j).mpr u) b, (admitir p _).mp (Nat.le_refl _), activo p⟩

theorem unico {p : List Nat} {techo : Nat → Prop} {j : Nat}
    (h : Paga p techo j) : j = umbral p := by
  apply Nat.le_antisymm _ ((admitir p j).mpr h.2.1)
  rcases h.2.2 with h0 | hm
  · omega
  · exact (admitir p _).mp (Nat.le_refl _) j hm

-- La resta en las capas de la apertura usa la misma entrada v.
theorem diferencia {m n v w : Nat} (a : n ≤ m) (b : w ≤ v) :
    n*v ≤ m*v ∧ m*w-n*w ≤ m*v-n*v := by
  refine ⟨Nat.mul_le_mul_right _ a, ?_⟩
  rw [← Nat.sub_mul, ← Nat.sub_mul]
  exact Nat.mul_le_mul_left _ b

theorem redondeo (x k : Nat) :
    x ≤ ((x+2^k-1)/2^k)*2^k := by
  have p := Nat.two_pow_pos k
  have f := Nat.mod_add_div (x+2^k-1) (2^k)
  have g := Nat.mod_lt (x+2^k-1) p
  rw [Nat.mul_comm]
  omega

theorem dosOTres {l m c k : Nat} (i : 276214 ≤ l+8) (f : l+8 ≤ 390167)
    (a : k ≤ 128) (s : 125743*m ≤ c) (b : c ≤ 126797*m)
    (x : c ≤ l) (y : l < c+126797+k) : m = 2 ∨ m = 3 := by omega

theorem tresCortos {x y : Nat} (p : 0<y)
    (h : y * 2^377229 ≤ x * 3^238005) :
    92001*y < 92000*x := by
  have a := Nat.mul_le_mul_left 92000 h
  have b := Nat.mul_lt_mul_of_pos_left (by decide +kernel :
    92001*3^238005 < 92000*2^377229) p
  rw [Nat.mul_left_comm y 92001, Nat.mul_left_comm y 92000] at b
  have t := Nat.lt_of_lt_of_le b a
  rw [← Nat.mul_assoc, ← Nat.mul_assoc 92000] at t
  exact Nat.lt_of_mul_lt_mul_right t

theorem conLargo {x y : Nat} (p : 0<y)
    (h : y * 3^159335 ≤ x * 2^252540) :
    27601*y < 27600*x := by
  have a := Nat.mul_le_mul_left 27600 h
  have b := Nat.mul_lt_mul_of_pos_left (by decide +kernel :
    27601*2^252540 < 27600*3^159335) p
  rw [Nat.mul_left_comm y 27601, Nat.mul_left_comm y 27600] at b
  have t := Nat.lt_of_lt_of_le b a
  rw [← Nat.mul_assoc, ← Nat.mul_assoc 27600] at t
  exact Nat.lt_of_mul_lt_mul_right t

theorem escala {N L : Nat} (h : N^2500 ≤ 2^(237214*L/400)) :
    N^1000000 ≤ (2^L)^237214 := by
  have c := Nat.pow_le_pow_left h 400
  rw [← Nat.pow_mul,← Nat.pow_mul] at c
  rw [← Nat.pow_mul]
  apply Nat.le_trans c
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cabe {N L : Nat} (m : 276214≤L)
    (n : N^1000000 ≤ (2^L)^237214) : N ≤ 2^((L-8)/3) :=
  Itinerarios.cabe m (Nat.le_trans n (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by decide)))

theorem minimo {L r : Nat} (h : 276285 ≤ L) (u : 512*2^L < r) :
    2^276294 < r := by
  apply Nat.lt_of_le_of_lt _ u
  rw [show 512 = 2^9 by decide, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms admitir
#print axioms activo
#print axioms primero
#print axioms unico
#print axioms diferencia
#print axioms redondeo
#print axioms dosOTres
#print axioms tresCortos
#print axioms conLargo
#print axioms escala
#print axioms cabe
#print axioms minimo

end Franjas.FaseConstante
