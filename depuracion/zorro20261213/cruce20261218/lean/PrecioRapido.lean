import ExtiendePresion

/-!
  Los factores auxiliares se redondean en sentidos opuestos. El
  producto de las cuotas no requiere aproximaciones en punto flotante.
-/
namespace Rapidez
open Finset Ratón.Flexible
variable {a b c d e i j k r s t x y z n u v N L H K : ℕ}
local notation "U" => (10000000:ℕ)
local notation "W" => (1000000:ℕ)
local notation "A" => (24082246:ℕ)
local notation "B" => (17411012:ℕ)
noncomputable section
def factor3 : ℝ := A/U
def factor2 : ℝ := B/U

theorem tres : 0<factor3 ∧ factor3^5≤3^4 := by norm_num [factor3]
theorem dos : 0<factor2 ∧ 2^4≤factor2^5 := by norm_num [factor2]

def tasa (k r s : ℕ) : ℝ := 2^(4*k)*factor3^r / (factor2^s * W)
def masa (k r s x c : ℕ) : ℝ := tasa k r s*valor x c

theorem tasas (k r s : ℕ) : 0<tasa k r s := by
  have := tres.1
  have := dos.1
  unfold tasa
  positivity

theorem inicial (hp : Pesos) (hx : ¬3 ∣ x) (k : ℕ) :
    (2:ℝ)^(4*k) ≤ 56*masa k 0 0 x 0 := by
  have ha : (W:ℝ) ≤ 56*valor x 0 := by exact_mod_cast (hp x 0 hx (by decide)).1
  simp only [masa,tasa,pow_zero,mul_one,one_mul]
  calc
    _ = ((2:ℝ)^(4*k)/W)*W := by rw [div_mul_cancel₀ _ (by positivity)]
    _ ≤ ((2:ℝ)^(4*k)/W)*(56*valor x 0) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    _ = _ := by ring

theorem factor (he : 1≤e) (ht : e≤12) :
    (coef e:ℝ)/U ≤ factor3/factor2^e := by
  have hd := dos.1
  rw [div_le_div_iff₀ (by positivity) (by positivity),factor3,factor2,div_pow,
    ←mul_div_assoc,div_mul_cancel₀ _ (by positivity),div_le_iff₀ (by positivity)]
  exact_mod_cast cubos e he ht

theorem arista (he : e∈hijos x c) (k r s : ℕ) :
    tasa k r s/U*cuota x c e ≤ masa k (r+1) (s+e) (hijo x e) (saldo c e) := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp he).1
  have ht : tasa k (r+1) (s+e)=tasa k r s*(factor3/factor2^e) := by
    rw [tasa,tasa,pow_add,pow_succ,mul_div_mul_comm]
    ring
  rw [masa,ht,cuota,Nat.cast_mul,←mul_assoc,div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (factor h1 h2) (tasas k r s).le) (Nat.cast_nonneg _)

theorem crece (hp : Pesos) (hx : ¬3 ∣ x) (hc : c≤7) (k r s : ℕ) :
    masa k r s x c ≤ ∑ e∈hijos x c, masa k (r+1) (s+e) (hijo x e) (saldo c e) := by
  have ht := tasas k r s
  have hl : (U:ℝ)*valor x c ≤ ∑ e∈hijos x c, (cuota x c e:ℝ) := by
    exact_mod_cast (hp x c hx hc).2.2.2
  calc
    _ = tasa k r s/U*(U*valor x c) := by rw [←mul_assoc,div_mul_cancel₀ _ (by positivity),masa]
    _ ≤ tasa k r s/U * ∑ e∈hijos x c, (cuota x c e:ℝ) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ _ := by rw [Finset.mul_sum];exact sum_le_sum (fun _ he => arista he ..)

#print axioms tres
#print axioms dos
#print axioms tasas
#print axioms inicial
#print axioms factor
#print axioms arista
#print axioms crece
end
end Rapidez
