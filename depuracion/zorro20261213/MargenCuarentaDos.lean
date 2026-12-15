/- En los plazos hasta 42, la distancia entre pendientes admisibles
   es suficiente para decidir el orden si n≥378 y no ha bajado. -/
import SerieExtrema
namespace RamaImpar.Extremos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 13000000
set_option maxRecDepth 20000
attribute [local irreducible] iterar peso T

def margen (j e : Nat) := decide (2^j*3^e<9*2^42 → 27*(2^j*3^e)<26*(9*2^42))

theorem tabla : (List.range 46).all (fun j => (List.range 46).all (margen j))=true := by
  decide +kernel

theorem distancia {j e h : Nat} (l : h≤42) (b : j+e≤h+3)
    (d : 2^j*3^e<9*2^h) : 27*(2^j*3^e)<26*(9*2^h) := by
  let k := 42-h
  have q : h+k=42 := by unfold k; omega
  have r := List.all_eq_true.mp (List.all_eq_true.mp tabla (j+k)
    (List.mem_range.mpr (by omega))) e (List.mem_range.mpr (by omega))
  simp only [margen,decide_eq_true_eq] at r
  rw [←q,Nat.pow_add,Nat.mul_right_comm (2^j),Nat.pow_add,←Nat.mul_assoc 9] at r
  have u := r (Nat.mul_lt_mul_of_pos_right d (Nat.two_pow_pos k))
  rw [←Nat.mul_assoc 27,←Nat.mul_assoc 26] at u
  exact Nat.lt_of_mul_lt_mul_right u

theorem errorSinDescenso {n h : Nat} (s : ∀ i, i≤h → n≤iterar i n) :
    3*n*(2^h*iterar h n) ≤ 3*n*(3^peso h n*n)+peso h n*(2^h*iterar h n) := by
  induction h with
  | zero => simp [peso,iterar]
  | succ h ih =>
    have v := ih (fun i l => s i (by omega))
    rw [(ultimo h n).1,(ultimo h n).2,Nat.pow_succ 2 h,Nat.mul_assoc (2^h)]
    rcases marcha (iterar h n) with ⟨a,b⟩|⟨a,b⟩
    · rwa [a,←b,Nat.add_zero]
    · have p := Nat.mul_le_mul_left (2^h) (s h (by omega))
      rw [a,←b,Nat.pow_succ 3 (peso h n),Nat.mul_add (2^h),Nat.mul_one,
          Nat.mul_left_comm (2^h) 3,Nat.mul_right_comm (3^peso h n) 3,
          Nat.mul_comm (3^peso h n*n) 3,Nat.mul_add (3*n),Nat.mul_left_comm (3*n) 3,
          Nat.mul_left_comm (3*n) 3, Nat.add_mul (peso h n),Nat.one_mul,
          Nat.mul_add (peso h n),Nat.mul_left_comm (peso h n) 3,Nat.mul_right_comm 3 n (2^h),
          Nat.mul_assoc 3 (2^h)]
      have := Nat.two_pow_pos h
      omega

#print axioms tabla
#print axioms distancia
#print axioms errorSinDescenso
end RamaImpar.Extremos
