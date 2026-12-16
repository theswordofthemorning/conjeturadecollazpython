/- Rigidez del número de impares entre dos extremos de la misma franja. -/
import MagnitudEnlace
namespace PesoEnlace
open Salidas TresUnos EntradaDirecta MagnitudEnlace

theorem intervalo {r j : Nat} (l : 2≤j) (u : j≤400) (a : 3^r<2^j)
    (b : 48898*2^j<98304*3^r) : 2^j<2*3^r := by
  have w : r<253 := by
    apply Nat.lt_of_not_ge
    intro z
    have := Nat.pow_le_pow_right (by decide : 0<3) z
    have := Nat.pow_le_pow_right (by decide : 0<2) u
    omega
  have m := hueco r (List.mem_range.mpr w)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤j by omega)
  rw [Nat.pow_add,show 2^1=2 by decide] at b ⊢
  have d : 2^i<3^r := by
    apply Nat.lt_of_not_ge
    intro v
    have eq : 2^i≠3^r := by
      have c : 3^r%2=1 := by rw [Nat.pow_mod]; simp
      cases i with
      | zero => omega
      | succ i => rw [Nat.pow_succ']; omega
    have t := (Nat.log2_lt (show 3^r≠0 from Nat.ne_of_gt (Nat.pow_pos (by decide)))).mpr
      (show 3^r<2^i by omega)
    have := Nat.pow_le_pow_right (show 0<2 by decide) (show (3^r).log2+1≤i by omega)
    omega
  omega

theorem ajustar {e f p j : Nat} (sf : f≤2) (l : 2≤j) (u : j≤400)
    (a : 3^(p+e)<2^j*3^f)
    (b : (49152-p)*(2^j*3^f)<98304*3^(p+e)) :
    ∃ r, p+e=r+f ∧ 2^j<2*3^r ∧ 3^r<2^j := by
  have t : p≤254 := by
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) u)
        (Nat.pow_le_pow_right (by decide : 0<3) sf)
    by_cases w : 255≤p
    · have := Nat.pow_le_pow_right (by decide : 0<3) (show 255≤p+e by omega)
      omega
    omega
  have w := Nat.mul_le_mul_right (2^j*3^f) (show 48898≤49152-p by omega)
  have c := Nat.lt_of_le_of_lt w b
  have g : f≤p+e := by
    by_cases h : p+e≤f
    · have := Nat.pow_le_pow_right (by decide : 0<3) h
      have := Nat.mul_le_mul_right (3^f) (Nat.pow_le_pow_right (by decide : 0<2) l)
      omega
    omega
  obtain ⟨r,v⟩ := Nat.exists_eq_add_of_le g
  rw [Nat.add_comm f r] at v
  rw [v,Nat.pow_add] at a c
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at c
  have z := Nat.lt_of_mul_lt_mul_right a
  exact ⟨r,v,intervalo l u z (Nat.lt_of_mul_lt_mul_right c),z⟩

#print axioms intervalo
#print axioms ajustar
end PesoEnlace
