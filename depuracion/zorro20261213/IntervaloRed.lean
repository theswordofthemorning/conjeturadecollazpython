/- Cotas para las clases finitas y comparación de rectas con parámetro natural. -/
namespace IntervaloRed

theorem descartar {a b c d : Nat} (f : c≤a) (g : d≤b) (n : Nat) :
    c+d*n ≤ a+b*n := Nat.add_le_add f (Nat.mul_le_mul_right n g)

theorem estricto {a b c d : Nat} (f : a<c) (g : b≤d) (n : Nat) :
    a+b*n < c+d*n := Nat.add_lt_add_of_lt_of_le f (Nat.mul_le_mul_right n g)

theorem zona (h p N : Nat) (g : N=8192*h) (c : N≤p+h) :
    4096*N ≤ 4097*p := by omega

theorem signos (a b k x n : Nat) (s : b*(x+1)=(a+1)*k) :
    (a+b*n+1)*(x+1)=(a+1)*(x+1+k*n) := by
  rw [show a+b*n+1=a+1+b*n by omega, Nat.add_mul, Nat.mul_add (a+1) (x+1),
    Nat.mul_right_comm b n, s, Nat.mul_assoc (a+1) k]

theorem crecer (R a b c : Nat) (h : 19 ≤ R) (g : 2^a*c < 3^(19+b)) :
    2^(a+(R-19))*c < 3^(R+b) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show 19+u-19=u by omega, show 19+u+b=19+b+u by omega,
      Nat.pow_add, Nat.pow_add 3, Nat.mul_right_comm]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right g (Nat.pow_pos (by decide)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) u))

theorem margenes (R : Nat) (h : 19≤R) :
    2^(R+17) < 3^(R+4) ∧ 2^(R+21)*2 < 3^(R+7) := by
  have f := crecer R 36 4 1 h (by decide)
  have g := crecer R 40 7 2 h (by decide)
  rw [show 36+(R-19)=R+17 by omega, Nat.mul_one] at f
  rw [show 40+(R-19)=R+21 by omega] at g
  exact ⟨f,g⟩

theorem presupuesto (h c l J r : Nat) (f : 1000000*(c+1)≤h)
    (g : l+28=h/5+c+108+(h/5+c+108+999)/1000)
    (j : J=(171*(l+28)+49)/50) (t : r = h-(108+2+l+J)) :
    r≥110 ∧ r+108+2+l+J=h ∧ 4794*l ≤ 1000*(h-108) ∧ 25000≤l := by omega

theorem periodo : 2^95 < 3^60 ∧ 3^60 < 2^96 := by decide +kernel

#print axioms descartar
#print axioms estricto
#print axioms zona
#print axioms signos
#print axioms margenes
#print axioms presupuesto
#print axioms periodo
end IntervaloRed
