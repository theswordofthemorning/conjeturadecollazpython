/- Desde 21 se puede mantener una pendiente normalizada en una misma
   franja. Los saltos de muestreo y los del recuento son distintos. -/
import CupoResto
namespace Franjas.Estrecha
open Cuenta
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 140000

def Dentro (j p : Nat) := 2^j ≤ 3^p ∧ 22000*3^p < 22001*2^j

theorem avanzar {j p d a : Nat} (m : Dentro j p)
    (menos : 3^a < 2^d) (mas : 2^(d+1054) < 3^(a+665)) :
    Dentro (j+d) (p+a) ∨ Dentro (j+(d+1054)) (p+(a+665)) := by
  have cociente : 22000*3^665 < 22001*2^1054 := by decide +kernel
  by_cases h : 2^(j+d) ≤ 3^(p+a)
  · left
    refine ⟨h,?_⟩
    rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt m.2))
      (Nat.mul_lt_mul_of_pos_left menos (by have := Nat.two_pow_pos j; omega))
  · right
    constructor
    · rw [Nat.pow_add 2 j,Nat.pow_add 3 p]
      exact Nat.le_trans (Nat.mul_le_mul_right _ m.1)
        (Nat.mul_le_mul_left _ (Nat.le_of_lt mas))
    · rw [← Nat.add_assoc,← Nat.add_assoc,Nat.pow_add 2 (j+d),Nat.pow_add 3 (p+a)]
      have l := Nat.mul_le_mul_right (22000*3^665) (Nat.le_of_not_ge h)
      have r := Nat.mul_lt_mul_of_pos_left cociente (Nat.two_pow_pos (j+d))
      rw [Nat.mul_left_comm, Nat.mul_left_comm (2^(j+d))] at l
      rw [Nat.mul_left_comm, Nat.mul_left_comm (2^(j+d)) 22001] at r
      exact Nat.lt_of_le_of_lt l r

theorem muestreo {j p : Nat} (m : Dentro j p) :
    Dentro (j+24727) (p+15601) ∨ Dentro (j+25781) (p+16266) :=
  avanzar (d:=24727) (a:=15601) m (by decide +kernel) (by decide +kernel)

theorem particion {j p : Nat} (m : Dentro j p) :
    Dentro (j+125743) (p+79335) ∨ Dentro (j+126797) (p+80000) :=
  avanzar (d:=125743) (a:=79335) m (by decide +kernel) (by decide +kernel)

def proxima (x : Nat × Nat) : Nat × Nat :=
  if 2^(x.1+24727) ≤ 3^(x.2+15601) then (x.1+24727,x.2+15601)
  else (x.1+25781,x.2+16266)

def muestra : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 => proxima (muestra n)

theorem conserva {j p : Nat} (m : Dentro j p)
    (h : 2^(j+24727) ≤ 3^(p+15601)) : Dentro (j+24727) (p+15601) := by
  refine ⟨h,?_⟩
  rw [Nat.pow_add 3 p,Nat.pow_add 2 j,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt m.2))
    (Nat.mul_lt_mul_of_pos_left (by decide +kernel : 3^15601 < 2^24727)
      (by have := Nat.two_pow_pos j; omega))

theorem firme (n : Nat) : Dentro (muestra n).1 (muestra n).2 := by
  induction n with
  | zero => unfold Dentro; decide +kernel
  | succ n ih =>
    rw [muestra,proxima]
    split
    · exact conserva ih (by assumption)
    · exact (muestreo ih).resolve_left fun x => by have := x.1; contradiction

theorem avance (n : Nat) :
    (muestra n).1 < (muestra (n+1)).1 ∧ (muestra (n+1)).1 ≤ (muestra n).1+25781 := by
  rw [muestra,proxima]
  split <;> simp <;> omega

theorem tope (n : Nat) : (muestra n).1 ≤ 25781*n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [Nat.mul_succ]
    exact Nat.le_trans (avance n).2 (Nat.add_le_add_right ih _)

theorem dosFranjas {p j w : Nat} (m : Dentro j p)
    (b : 999999*2^(21+j)<1000000*3^w)
    (t : 2*3^w<17*2^(21+j)) :
    (w=14+p ∧ 36*2^(21+j)≤16*3^w ∧ 16*3^w<37*2^(21+j)) ∨
    (w=15+p ∧ 109*2^(21+j)≤16*3^w ∧ 16*3^w<110*2^(21+j)) := by
  unfold Dentro at m
  rw [Nat.pow_add 2 21] at b t ⊢
  have l : 14+p≤w := by
    apply Classical.byContradiction
    intro h
    have u := Nat.pow_le_pow_right (by decide : 0<3) (by omega : w≤13+p)
    rw [Nat.pow_add 3 13] at u
    omega
  have h : w≤15+p := by
    apply Classical.byContradiction
    intro h
    have u := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 16+p≤w)
    rw [Nat.pow_add 3 16] at u
    omega
  rcases (show w=14+p ∨ w=15+p by omega) with e|e
  · left; rw [e,Nat.pow_add 3 14]; omega
  · right; rw [e,Nat.pow_add 3 15]; omega

#print axioms muestreo
#print axioms particion
#print axioms firme
#print axioms tope
#print axioms dosFranjas
end Franjas.Estrecha
