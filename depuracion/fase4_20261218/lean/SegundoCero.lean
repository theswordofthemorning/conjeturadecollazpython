import PalabraTrasladada

/- Tras los unos iniciales, la primera letra falsa se reconoce por
   la paridad. Si el aporte está bajo el siguiente escalón de la
   potencia de tres se reconoce también todo el resto de la palabra. -/
namespace TramoFinal

variable {u v w : Pal} {m n d : ℕ}

theorem responde (n : ℕ) (u v : Pal)
    (ht : aporte (false :: u) < 3^(unos u+1))
    (hl : (I n ++ false :: u).length = v.length)
    (ho : unos (I n ++ false :: u) ≤ unos v)
    (he : aporte (I n ++ false :: u) = aporte v) :
    I n ++ false :: u = v := by
  induction n generalizing v with
  | zero =>
    change (false :: u).length = v.length at hl
    change aporte (false :: u) = aporte v at he
    change unos u ≤ unos v at ho
    cases v with
    | nil => simp at hl
    | cons b v =>
      cases b
      · have eh : unos u = unos (false :: v) := by
          by_contra hn
          have h₁ : unos u + 1 ≤ unos v := by
            change unos u ≤ unos v at ho
            change unos u ≠ unos v at hn
            omega
          have h₂ : (3:ℕ)^(unos u+1) ≤ 3^unos v := Nat.pow_le_pow_right (by decide) h₁
          rw [he,aporte] at ht
          omega
        exact identifica hl eh he
      · have h := paridad u
        rw [he,aporte] at h
        omega
  | succ n ih =>
    rw [I_sig,List.cons_append] at hl ho he ⊢
    cases v with
    | nil => simp at hl
    | cons b v =>
      cases b
      · have h := paridad v
        rw [← he,aporte] at h
        omega
      · simp only [List.length_cons,Nat.succ.injEq] at hl
        simp only [unos] at ho
        simp only [aporte] at he
        rw [ih v hl (by omega) (by omega)]

theorem cubos (m : ℕ) : 2^(3*m)*3^m ≤ (3:ℕ)^(3*m) := by
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem racha_basta (v : Pal) {b : ℕ} (hb : 3*ceros v ≤ b) :
    aporte (false :: (I b ++ v)) < 3^(unos (I b ++ v)+1) := by
  have c : 2^b * 3^ceros v ≤ (3:ℕ)^b := by
    obtain ⟨e,h⟩ := Nat.exists_eq_add_of_le hb
    rw [h,pow_add,pow_add]
    rw [mul_right_comm]
    exact Nat.mul_le_mul (cubos (ceros v)) (Nat.pow_le_pow_left (by decide) e)
  have h : 2^b * aporte v < 3^(b+unos v) := by
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (chica v) (by positivity : 0<2^b))
    rw [←largo v,Nat.add_comm (unos v),pow_add,pow_add,←mul_assoc]
    exact Nat.mul_le_mul_right _ c
  rw [aporte,prefijo,unos_suma,unos_I,pow_succ]
  omega

theorem racha_doble (n : ℕ) {b : ℕ} (hb : 3*ceros u ≤ b)
    (hl : (I n ++ false :: (I b ++ u)).length = v.length)
    (ho : unos (I n ++ false :: (I b ++ u)) ≤ unos v)
    (he : aporte (I n ++ false :: (I b ++ u)) = aporte v) :
    I n ++ false :: (I b ++ u) = v :=
  responde n _ _ (racha_basta u hb) hl ho he

end TramoFinal

#print axioms TramoFinal.racha_doble
