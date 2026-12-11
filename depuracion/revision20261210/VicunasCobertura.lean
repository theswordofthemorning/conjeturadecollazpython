import VicunasCorte

namespace VicunasCobertura
open VicunasMenores

/-- La ventaja inicial de un impar compensa el factor tres entre los sitios. -/
theorem prolongar (h a k : ℕ)
    (sitio : I h a = I h (3*a+2))
    (peso : S h a = S h (3*a+2)+1) :
    I h (a+2^h*k) = I h (3*(a+2^h*k)+2) ∧
    S h (a+2^h*k) = S h (3*(a+2^h*k)+2)+1 := by
  obtain ⟨ia, sa⟩ := traslado h a k
  obtain ⟨ib, sb⟩ := traslado h (3*a+2) (3*k)
  rw [show 3*(a+2^h*k)+2 = (3*a+2)+2^h*(3*k) by ring, ia, ib, sa, sb]
  constructor
  · rw [sitio, peso, pow_succ]
    ring
  · exact peso

theorem sector_tres (k : ℕ) :
    I 8 (184+256*k) = I 8 (3*(184+256*k)+2) ∧
    S 8 (184+256*k) = S 8 (3*(184+256*k)+2)+1 :=
  prolongar 8 184 k (by decide +kernel) (by decide +kernel)

theorem sector_siete (k : ℕ) :
    I 9 (236+512*k) = I 9 (3*(236+512*k)+2) ∧
    S 9 (236+512*k) = S 9 (3*(236+512*k)+2)+1 :=
  prolongar 9 236 k (by decide +kernel) (by decide +kernel)

theorem alturas : (2:ℕ)^(14+8) < 3^14 ∧ (2:ℕ)^(16+9) < 3^16 := by decide +kernel

end VicunasCobertura

#print axioms VicunasCobertura.sector_tres
#print axioms VicunasCobertura.sector_siete
#print axioms VicunasCobertura.alturas
