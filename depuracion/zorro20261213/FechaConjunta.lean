/- Márgenes suficientes para reservar el encuentro y prescribir el reloj propio. -/
namespace FechaConjunta

theorem presupuesto (h d c Q t C b l J P : Nat)
    (tam : 1000000*(1+c)≤h) (ini : 22≤d) (tope : 700*d≤h)
    (tern : 7*Q≤17*d+20) (coste : 200*t≤317*Q+200)
    (plazo : C=h/5+c+t) (holgura : b=(C+999)/1000) (centro : l+28=C+b)
    (serie : J=(171*(l+28)+49)/50) (racha : P=h-(t+d+18+J+l)) :
    P+t+d+18+J+l=h ∧ 4794*l ≤ 1000*(h-(t+d+18)) ∧
    25000≤l ∧ 370*l≤1000*P ∧ 3790*l≤1000*(P+J) := by
  omega

theorem crecimiento : 3^175 > 2^(175+21)*8 := by decide +kernel

theorem avanzar (R h p z : Nat) (g : 175 ≤ R)
    (i : 2^(R+21)*(z+1) ≥ 3^R*(81*p+20)) (c : h ≤ 54*p+14) :
    3*h < z+1 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le g
  have j := Nat.mul_lt_mul_of_pos_right crecimiento
    (show 0 < 2^u from Nat.pow_pos (by decide))
  have v := Nat.mul_le_mul_left (3^175)
    (Nat.pow_le_pow_left (show 2≤3 by decide) u)
  have a : 2^(175+u+21)*8 < 3^(175+u) := by
    rw [show 175+u+21 = 175+21+u by omega,Nat.pow_add 2,Nat.pow_add 3]
    rw [Nat.mul_right_comm]
    exact Nat.lt_of_lt_of_le j v
  have w := Nat.mul_le_mul_right (81*p+20) (Nat.le_of_lt a)
  have o := Nat.le_of_mul_le_mul_left
    (show 2^(175+u+21)*(8*(81*p+20)) ≤ 2^(175+u+21)*(z+1) by
      rw [← Nat.mul_assoc]; exact Nat.le_trans w i)
    (show 0 < 2^(175+u+21) from Nat.pow_pos (by decide))
  omega

#print axioms presupuesto
#print axioms crecimiento
#print axioms avanzar
end FechaConjunta
