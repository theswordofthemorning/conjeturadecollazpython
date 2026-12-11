import VicunasMenores

namespace VicunasMenores

/-- Las dos distancias crecientes se reúnen en la quinta salida impar. -/
theorem quinta_impar (k : ℕ) :
    I 5 (96*k+16) = 9*k+2 ∧ S 5 (96*k+16) = 1 ∧
    I 5 (96*k+20) = 9*k+2 ∧ S 5 (96*k+20) = 1 ∧
    I 5 (32*k+6) = 9*k+2 ∧ S 5 (32*k+6) = 2 := by
  have c0 : T (96*k+16) = 48*k+8 := by unfold T; split <;> omega
  have c1 : T (48*k+8) = 24*k+4 := by unfold T; split <;> omega
  have c2 : T (24*k+4) = 12*k+2 := by unfold T; split <;> omega
  have c3 : T (12*k+2) = 6*k+1 := by unfold T; split <;> omega
  have c4 : T (6*k+1) = 9*k+2 := by unfold T; split <;> omega
  have a0 : T (96*k+20) = 48*k+10 := by unfold T; split <;> omega
  have a1 : T (48*k+10) = 24*k+5 := by unfold T; split <;> omega
  have a2 : T (24*k+5) = 36*k+8 := by unfold T; split <;> omega
  have a3 : T (36*k+8) = 18*k+4 := by unfold T; split <;> omega
  have a4 : T (18*k+4) = 9*k+2 := by unfold T; split <;> omega
  have b0 : T (32*k+6) = 16*k+3 := by unfold T; split <;> omega
  have b1 : T (16*k+3) = 24*k+5 := by unfold T; split <;> omega
  simp only [I,S,c0,c1,c2,c3,c4,a0,a1,a2,a3,a4,b0,b1]
  simp [Nat.add_mod, Nat.mul_mod]

theorem margen_sufijo :
    (3:ℕ)*49^60 < 50^60 ∧ (90:ℕ)*49^4 < 6*14*50^4 ∧ (9:ℕ)^6 > 2*8^6 := by
  decide +kernel

end VicunasMenores

#print axioms VicunasMenores.quinta_impar
#print axioms VicunasMenores.margen_sufijo
