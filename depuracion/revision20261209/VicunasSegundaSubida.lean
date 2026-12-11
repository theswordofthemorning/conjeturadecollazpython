import VicunasCorte

namespace VicunasMenores

theorem orbita_uno_dos (l x : ℕ) (hx : x=1 ∨ x=2) : I l x=1 ∨ I l x=2 := by
  induction l generalizing x with
  | zero => exact hx
  | succ l ih =>
    apply ih (T x)
    rcases hx with rfl|rfl <;> decide

/-- Una raíz positiva menor que dos veces el umbral obliga a gastar otro impar. -/
theorem corte_protegido (l a u v k w : ℕ) (hk : 0<k) (hw : 0<w)
    (hc : w<2*3^k) (ha : a<3^v*u) (hy : I l a=3^k*(3^v*u)+w) :
    v+k<S l a := by
  by_contra! hle
  let r := S l a
  let b := v+k-r
  have hr : r+b=v+k := by dsimp [r,b]; omega
  have pot : 3^r*3^b=3^v*3^k := by rw [←pow_add,hr,pow_add]
  let Q := 3^b*u
  have hQ : 3^r*Q=3^k*(3^v*u) := by
    dsimp [Q]; rw [←mul_assoc,pot]; ring
  have hg : 2^l*Q ≤ a := by
    by_contra! hf
    have hh := techo l a Q hf
    change I l a < 3^r*Q at hh
    rw [hQ,hy] at hh
    omega
  let z := a-2^l*Q
  have hz : a=z+2^l*Q := by dsimp [z]; omega
  obtain ⟨hi,hs⟩ := traslado l z Q
  rw [←hz] at hi hs
  change r=S l z at hs
  rw [←hs,hQ,hy] at hi
  have hzw : I l z=w := by omega
  have hzpos : 0<z := by
    by_contra! hn
    rw [show z=0 by omega,cero_fijo] at hzw
    omega
  have costo : 2^l*3^b < 3^v := by
    apply Nat.lt_of_mul_lt_mul_right
    change (2^l*3^b)*u < 3^v*u
    rw [mul_assoc]
    exact lt_of_le_of_lt hg ha
  have ganancia : 2^l*3^k < 3^r := by
    apply Nat.lt_of_mul_lt_mul_right
    change (2^l*3^k)*3^b < 3^r*3^b
    rw [pot,mul_right_comm]
    exact Nat.mul_lt_mul_of_pos_right costo (by positivity)
  have al := (aditivo l z).1
  rw [←hs,hzw] at al
  have limite : 2^l*w < 2^l*(2*3^k) := Nat.mul_lt_mul_of_pos_left hc (by positivity)
  have hz1 : z=1 := by
    by_contra hn
    have hz2 : 2≤z := by omega
    have lo := Nat.mul_le_mul_left (3^r) hz2
    nlinarith only [lo,al,limite,ganancia]
  obtain h1|h2 := orbita_uno_dos l z (Or.inl hz1)
  all_goals
    have tres : 3≤3^k := (show 3^1≤3^k from Nat.pow_le_pow_right (by decide) hk)
    rw [hz1,mul_one] at al
    have en : w≤2 := by omega
    have baja := Nat.mul_le_mul_left (2^l) en
    have sube := Nat.mul_le_mul_left (2^l) tres
    omega

end VicunasMenores

#print axioms VicunasMenores.orbita_uno_dos
#print axioms VicunasMenores.corte_protegido
