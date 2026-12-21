/- Codex B. Ventana 34 a 38, hasta nueve pasos extra en la inversión. -/
namespace CodexBAncho

theorem control {d s n : Nat} (h : d+s ≤ n) :
    3^s * 2^d ≤ 3^n := by
  have a := Nat.pow_le_pow_left (by decide : 2 ≤ 3) d
  calc
    _ ≤ 3^s * 3^d := Nat.mul_le_mul_left _ a
    _ = 3^(s+d) := (Nat.pow_add _ _ _).symm
    _ ≤ 3^n := Nat.pow_le_pow_right (by decide) (by omega)

theorem intermedio {d s k y : Nat} (h : d+k+s ≤ 47)
    (hy : y < 3^(s+1)*2^d) :
    y * 2^k < 2^77 ∧ (y * 2^k - 1) / 3 < 3^s * 2^(d+k) := by
  have b : y * 2^k < 3^(s+1) * 2^(d+k) := by
    rw [Nat.pow_add 2,←Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hy (Nat.pow_pos (by decide))
  constructor
  · have e := control (n:=48) (d:=d+k) (s:=s+1) (by omega)
    exact Nat.lt_trans (Nat.lt_of_lt_of_le b e) (by decide +kernel)
  · rw [Nat.pow_succ',Nat.mul_assoc] at b
    omega

theorem banda {d s y : Nat} (h : d+s ≤ 40) (hy : y < 3^s*2^d) :
    y < 2^64 := by
  have e := control h
  exact Nat.lt_trans (Nat.lt_of_lt_of_le hy e) (by decide +kernel)

theorem terminal {d y : Nat} (h : d ≤ 47) (hy : y < 3^0*2^d) :
    y < 2^47 := by
  simp only [Nat.pow_zero,Nat.one_mul] at hy
  exact Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) h)

theorem ejemplo :
    let z := 3^35-1
    let v := 3*z+z%3
    let a := (v*2^9-1)/3
    v=3^36-1 ∧ v%3=2 ∧ (v*2^9-1)%3=0 ∧
    a=25616151090687849813 ∧ 2^64<a ∧ a<2^128 := by
  decide +kernel

#print axioms control
#print axioms intermedio
#print axioms banda
#print axioms terminal
#print axioms ejemplo
end CodexBAncho
