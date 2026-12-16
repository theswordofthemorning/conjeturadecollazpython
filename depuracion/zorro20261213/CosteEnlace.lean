/- Para duraciones desde 28, el coste entero 7j−11r es al menos tres.
   En la igualdad sólo quedan 35 y 46 pasos. -/
import EnlaceInterior
namespace CosteEnlace

theorem crece {d m j : Nat} (e : d*2048^m<2187^m) (h : m≤j) :
    d*2048^j<2187^j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right e (Nat.pow_pos (by decide)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

theorem ajustar {j r d : Nat} (q : 3^r<2^j) (g : 3^d*2048^j<2187^j) :
    d+11*r<7*j := by
  have p := Nat.pow_lt_pow_left q (show 11≠0 by decide)
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm r,Nat.mul_comm j,Nat.pow_mul 2] at p
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp
  rw [Nat.pow_add,Nat.pow_mul 3 7]
  exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left p (Nat.pow_pos (by decide))) g

theorem coste {j r : Nat} (h : 28≤j) (q : 3^r<2^j) :
    11*r+3≤7*j ∧ (11*r+3=7*j → j=35 ∨ j=46) := by
  by_cases l : 51≤j
  · have := ajustar (d:=3) q (crece (m:=51) (by decide +kernel) l)
    omega
  by_cases z : 34≤j
  · have := ajustar (d:=2) q (crece (m:=34) (by decide +kernel) z)
    omega
  have := ajustar (d:=1) q (crece (m:=28) (by decide +kernel) h)
  omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem tabla : ∀ j ∈ List.range 401, 2^j<2*3^((7*j-30)/11) → j≥280 → j=394 :=
  by decide +kernel

theorem diez {n j r : Nat} (h : 28*n≤j) (l : j≤400)
    (a : 2^j<2*3^r) (p : 11*r+3*n≤7*j) (g : 10≤n) :
    n=10 ∧ j=394 ∧ r=248 ∧ 11*r+3*n=7*j := by
  have v := Nat.pow_le_pow_right (show 0<3 by decide)
    (show r≤(7*j-30)/11 by omega)
  have e := tabla j (List.mem_range.mpr (by omega)) (by omega) (by omega)
  subst j
  by_cases w : r≤247
  · have := Nat.pow_le_pow_right (show 0<3 by decide) w
    omega
  omega

#print axioms crece
#print axioms coste
#print axioms tabla
#print axioms diez
end CosteEnlace
