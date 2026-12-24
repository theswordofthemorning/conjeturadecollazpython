import CodexBAvocetasRestosDeUnaRecta

/- Codex B · R720 · Avocetas. El mismo corte funciona para las dos distancias, incluido cualquier margen extra que se haya pedido. -/
namespace CodexBAvocetasConservarElInterior
open CodexBAvocetasRestosDeUnaRecta (mantiene)

variable {a b d C x z u v : ℤ} {M : ℕ}

theorem cuatro (h : |b|+|d| * (M:ℤ)<x) :
    (-x < -b-d*M ∧ -b-d*M<x) ∧ (-x<b-d*M ∧ b-d*M<x) := by
  have t : |d*(M:ℤ)|=|d| * (M:ℤ) := by rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤M)]
  have p := le_abs_self b
  have q := neg_le_abs b
  have r := le_abs_self (d*(M:ℤ))
  have l := neg_le_abs (d*(M:ℤ))
  omega

theorem interior (t : d≠0) (l : (M:ℤ)<z) (r : z+M<C*x)
    (h : |b|+|d| * (M:ℤ)<x) (k : |b|+|d| * (M:ℤ)<u)
    (f : d*z=a*x-b) (g : d*v=a*u-b) :
    (M:ℤ)<v ∧ v+M<C*u := by
  obtain ⟨⟨p,q⟩,⟨s,y⟩⟩ := cuatro h
  obtain ⟨⟨P,Q⟩,⟨S,Y⟩⟩ := cuatro k
  have m : 0<v-M := mantiene (a:=a) (z:=z-M) t (by omega) p q P Q
    (by linear_combination f) (by linear_combination g)
  have w : 0<C*u-v-M := mantiene (a:=d*C-a) (z:=C*x-z-M) t (by omega) s y S Y
    (by linear_combination -f) (by linear_combination -g)
  omega

end CodexBAvocetasConservarElInterior
#print axioms CodexBAvocetasConservarElInterior.cuatro
#print axioms CodexBAvocetasConservarElInterior.interior
