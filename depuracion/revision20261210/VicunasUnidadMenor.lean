import VicunasCorte

namespace VicunasMenores

/-- Criterio local en cualquier sitio de la órbita del candidato. -/
theorem unidad_menor_en_sitio (b j h : ℕ)
    (divisible : 3^(h+1) ∣ I j b + 1)
    (altura : 2^h * (I j b + 1) ≤ b * 3^h) :
    ∃ z, 0 < z ∧ z < b ∧ z % 3 = 2 ∧ I h z = I j b ∧ S h z = h := by
  obtain ⟨k, hk⟩ := divisible
  rw [pow_succ] at hk
  have hkpos : 0 < k := by
    by_contra! hz
    simp [show k = 0 by omega] at hk
  let a := 2^h * (3*k)
  have ha : a = 3*(2^h*k) := by dsimp [a]; ring
  have hp : 0 < 2^h*k := by positivity
  have hab : a ≤ b := by
    apply Nat.le_of_mul_le_mul_right (c := 3^h) _ (by positivity)
    calc
      a*3^h = 2^h*(3^h*3*k) := by dsimp [a]; ring
      _ ≤ b*3^h := hk ▸ altura
  obtain ⟨hi, hs⟩ := racha_construida h (3*k) (by omega)
  refine ⟨a-1, ?_, ?_, ?_, ?_, hs⟩
  · omega
  · omega
  · omega
  · change I h (2^h*(3*k)-1) = I j b
    rw [hi, ← Nat.mul_assoc, ← hk]
    omega

/-- Dos entradas impares a 2p dan un origen menor para p=9k+4. -/
theorem entrada_menor_a_raiz (k : ℕ) :
    I 3 (8*k+3) = 9*k+4 ∧ 8*k+3 < 9*k+4 ∧
    ((8*k+3)%3 ≠ 0 ↔ k%3 ≠ 0) := by
  have h₁ : T (8*k+3) = 12*k+5 := by unfold T; split <;> omega
  have h₂ : T (12*k+5) = 18*k+8 := by unfold T; split <;> omega
  have h₃ : T (18*k+8) = 9*k+4 := by unfold T; split <;> omega
  simp only [I, h₁, h₂, h₃, true_and]
  omega

theorem entrada_menor_en_dos_ramas (k : ℕ) :
    I 6 (64*k+7) = 81*k+10 ∧ 64*k+7 < 81*k+10 ∧
    ((64*k+7)%3 ≠ 0 ↔ k%3 ≠ 2) := by
  have a : T (64*k+7) = 96*k+11 := by unfold T; split <;> omega
  have b : T (96*k+11) = 144*k+17 := by unfold T; split <;> omega
  have c : T (144*k+17) = 216*k+26 := by unfold T; split <;> omega
  have d : T (216*k+26) = 108*k+13 := by unfold T; split <;> omega
  have e : T (108*k+13) = 162*k+20 := by unfold T; split <;> omega
  have f : T (162*k+20) = 81*k+10 := by unfold T; split <;> omega
  simp only [I, a, b, c, d, e, f, true_and]
  omega

/-- Entrada lateral en la clase impar de 2050 módulo 2187. -/
theorem entrada_lateral (k : ℕ) :
    I 10 (3072*k+2975) = T (4374*k+4237) ∧
    3072*k+2975 < 4374*k+4237 ∧ (3072*k+2975)%3 = 2 := by
  have h0 : T (3072*k+2975) = 4608*k+4463 := by unfold T; split <;> omega
  have h1 : T (4608*k+4463) = 6912*k+6695 := by unfold T; split <;> omega
  have h2 : T (6912*k+6695) = 10368*k+10043 := by unfold T; split <;> omega
  have h3 : T (10368*k+10043) = 15552*k+15065 := by unfold T; split <;> omega
  have h4 : T (15552*k+15065) = 23328*k+22598 := by unfold T; split <;> omega
  have h5 : T (23328*k+22598) = 11664*k+11299 := by unfold T; split <;> omega
  have h6 : T (11664*k+11299) = 17496*k+16949 := by unfold T; split <;> omega
  have h7 : T (17496*k+16949) = 26244*k+25424 := by unfold T; split <;> omega
  have h8 : T (26244*k+25424) = 13122*k+12712 := by unfold T; split <;> omega
  have h9 : T (13122*k+12712) = 6561*k+6356 := by unfold T; split <;> omega
  have hp : T (4374*k+4237) = 6561*k+6356 := by unfold T; split <;> omega
  simp only [I, hp, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, true_and]
  omega

/-- Cuatro cimas de un mismo cofactor comparten el sitio a los ocho pasos. -/
theorem cuatro_cimas (k j : ℕ) (hj : j ≤ 3) :
    I 8 (3^j*(256*k+147)-1) = 47+81*k := by
  have trasladar (x m s : ℕ) (hx : I 8 x = 47) (hs : S 8 x = s)
      (hm : 3^s*m=81) : I 8 (x+2^8*(m*k)) = 47+81*k := by
    rw [(traslado 8 x (m*k)).1, hx, hs, ← Nat.mul_assoc, hm]
  have casos : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases casos with rfl | rfl | rfl | rfl
  · have h := trasladar 146 1 4 (by decide) (by decide) (by decide)
    convert h using 2
    omega
  · have h := trasladar 440 3 3 (by decide) (by decide) (by decide)
    convert h using 2
    omega
  · have h := trasladar 1322 9 2 (by decide) (by decide) (by decide)
    convert h using 2
    omega
  · have h := trasladar 3968 27 1 (by decide) (by decide) (by decide)
    convert h using 2
    omega

end VicunasMenores

#print axioms VicunasMenores.unidad_menor_en_sitio

#print axioms VicunasMenores.entrada_menor_a_raiz

#print axioms VicunasMenores.entrada_menor_en_dos_ramas

#print axioms VicunasMenores.entrada_lateral

#print axioms VicunasMenores.cuatro_cimas
