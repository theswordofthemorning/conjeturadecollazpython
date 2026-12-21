import FallosCortes

/- El margen d-1/500 absorbe el polinomio en el ancho.
   Se conserva una constante absoluta explícita. -/
namespace Visitas
open Real Finset TablaCritica
noncomputable section
variable {m u : ℕ}

def exponente : ℝ := 499/500
def limite : ℝ := 19^4 * constante * (1000000:ℝ)^5
def techo (m : ℕ) : ℝ := (2:ℝ)^(exponente*m)

theorem techo_pos (m : ℕ) : 0 < techo m := by unfold techo; positivity
theorem limite_nn : 0 ≤ limite := by have := constante_nn;unfold limite; positivity

theorem polinomio (m : ℕ) :
    ((m:ℝ)+1)^5 ≤ 1000000^5*(2:ℝ)^((m:ℝ)/100000) := by
  have z := Nat.cast_nonneg (α:=ℝ) m
  have h : (m:ℝ)+1 ≤ 1000000*Real.exp (m/1000000) := by
    linarith only [add_one_le_exp ((m:ℝ)/1000000)]
  apply (pow_le_pow_left₀ (by positivity) h 5).trans
  rw [mul_pow,←exp_nat_mul,rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have f := mul_le_mul_of_nonneg_right log_two_gt_d9.le z
  norm_num only [Nat.cast_ofNat]
  linarith only [f,z]

theorem absorbe (m : ℕ) :
    ((2:ℝ)^((m:ℝ)/100000))*2^m = techo m * 2^(d*m) := by
  rw [techo,←rpow_natCast 2 m,←rpow_add (by norm_num : (0:ℝ)<2),
    ←rpow_add (by norm_num : (0:ℝ)<2)]
  unfold exponente d
  congr 1
  ring

theorem ahorro (s : Finset ℕ) (hs : ∀ x∈s, u≤x ∧ x<u+2^m)
    (e : ∀ x∈s, ¬ Regular m x) :
    (#s:ℝ) ≤ limite * techo m := by
  have c := constante_nn
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^(d*m))
  calc
    _ ≤ _ := irregulares s hs e
    _ ≤ 19^4*constante*(1000000^5*(2:ℝ)^((m:ℝ)/100000))*2^m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (polinomio m) (by positivity))
        (by positivity)
    _ = limite*((2:ℝ)^((m:ℝ)/100000)*2^m) := by unfold limite; ring
    _ = _ := by rw [absorbe,mul_assoc]

theorem pequeno (l : m≤300000) : (2:ℝ)^m ≤ 2^600 * techo m := by
  have e : (m:ℝ) ≤ 300000 := by exact_mod_cast l
  rw [techo,←rpow_natCast 2 m,←rpow_natCast 2 600,
      ←rpow_add (by norm_num : (0:ℝ)<2)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  norm_num only [exponente,Nat.cast_ofNat]
  linarith only [e]

end
end Visitas

#print axioms Visitas.polinomio
#print axioms Visitas.ahorro
#print axioms Visitas.pequeno
