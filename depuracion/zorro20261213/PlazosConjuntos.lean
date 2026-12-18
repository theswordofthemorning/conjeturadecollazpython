/- Separación y márgenes cuando se examinan ventanas en la terminación. -/
namespace PlazosConjuntos

theorem longitud (k J L : Nat) (u : 171*L ≤ 50*J) (v : k+28=J+L)
    (p : 28≤L) : 2^(k+1+(L-4)) < 3^J := by
  have e : 2^(271*L) < 3^(171*L) := by
    rw [Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_lt_pow_left (by decide +kernel) (by omega)
  have step : 2^(50*(k+1+(L-4))) < 3^(50*J) := by
    have w : 2^(50*(k+1+(L-4))) ≤ 2^(271*L)*2^(50*J-171*L) := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have b := Nat.mul_lt_mul_of_pos_right e
        (show 0 < 2^(50*J-171*L) from Nat.pow_pos (by decide))
    have c := Nat.mul_le_mul_left (3^(171*L))
        (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) (50*J-171*L))
    rw [← Nat.pow_add, show 171*L+(50*J-171*L)=50*J by omega] at c
    exact Nat.lt_of_le_of_lt w (Nat.lt_of_lt_of_le b c)
  rw [Nat.mul_comm 50, Nat.mul_comm 50 J,Nat.pow_mul,Nat.pow_mul] at step
  apply Nat.lt_of_not_ge
  intro f
  exact Nat.not_le_of_gt step (Nat.pow_le_pow_left f 50)

theorem margenes (h R J l : Nat) (g : 4794*l ≤ 1000*h) (j : 50*J ≤ 171*(l+28)+49)
    (u : 171*(l+28) ≤ 50*J) (e : R+l+J+2=h) (t : 25000 ≤ l) :
    370*l ≤ 1000*R ∧ 3790*l ≤ 1000*(R+J) ∧
    ∀ a z : Nat, J=a+z → 100*z < l →
      3410*l ≤ 1000*a ∧ 3780*l ≤ 1000*(R+a) := by
  refine ⟨by omega, by omega, ?_⟩
  intro a z f k
  omega

theorem limites :
    (840000-17*317)*1000000 > 4794*1001*(168000+17*317) ∧
    24*1000000 > 4794*1001*5 ∧
    2*3^4 < 4^4 ∧ 3^171 > 2^271 := by
  decide +kernel

#print axioms longitud
#print axioms margenes
#print axioms limites
end PlazosConjuntos
