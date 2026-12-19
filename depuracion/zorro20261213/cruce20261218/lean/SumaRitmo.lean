import CortesLimpios

/-!
  La banda de las fechas aporta un factor 4^h y la de los pesos
  aproximadamente 2^h. Resulta suficiente 8*tasa^60<1.
-/
namespace Ritmo
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power CollatzLocal.Curve
open scoped Classical
noncomputable section
variable {h : ℕ} {S : Finset ℕ}

def base (h : ℕ) : ℕ := 4^h

def c1 : ℝ := 14901^2*10002*15*64
def c2 : ℝ := 14901*2100000000*10002*8/(1-tasa)

def ratio : ℝ := 8*tasa^60

def cuenta (h : ℕ) := c1*(1/1024)^h + c2*((h:ℝ)+1)*ratio^h

theorem razon : 0 < ratio ∧ ratio < 1 := by
  have he := parametros.2.2.2
  exact ⟨mul_pos (by norm_num) (pow_pos he.1 _),he.2.2.2⟩

theorem cuenta_pos (h : ℕ) : 0 ≤ cuenta h := by
  have hv : 0 < 1-tasa := sub_pos.mpr parametros.2.2.2.2.1
  have hr := razon.1
  unfold cuenta c1 c2
  positivity

theorem suma : Summable cuenta := by
  have h1 := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/1024)
    (by norm_num)).mul_left c1
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 1
    (by rw [Real.norm_eq_abs,abs_of_pos razon.1]; exact razon.2 : ‖ratio‖ < 1)
  have h3 := summable_geometric_of_lt_one razon.1.le razon.2
  apply (h1.add ((h2.add h3).mul_left c2)).congr
  intro h
  dsimp [cuenta]
  ring

theorem cota1 (h : ℕ) : 14900*(base h:ℝ)+1 ≤ 14901*base h := by
  have hl : (1:ℝ) ≤ base h := by exact_mod_cast (show 1 ≤ base h by unfold base; exact Nat.one_le_pow _ _ (by decide))
  linarith

theorem cota2 (h : ℕ) : limite h (base (h+1))+1 ≤ 2100000000*((h:ℝ)+1)*2^(h+1) := by
  have eq : (base (h+1):ℝ) = (2^(h+1):ℝ)^2 := by
    rw [base,Nat.cast_pow,Nat.cast_ofNat,pow_right_comm]
    norm_num
  have hg : radio h (base (h+1)) ≤ ((h:ℝ)+1)*2^(h+1) := by
    rw [radio,eq,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
    gcongr
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [Nat.cast_nonneg (α:=ℝ) h]⟩
  have hl := le_mul_of_one_le_right (by positivity : 0≤ (h:ℝ)+1)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=h+1))
  unfold limite
  linarith only [hg,hl,Nat.cast_nonneg (α:=ℝ) h]

theorem malos1 (hs : ∀ x ∈ S, x < 2^base (h+1) ∧ ¬Limpio h x) :
    harm S ≤ c1*(1/1024)^h := by
  have hh : (1:ℝ) ≤ base (h+1) := by
    exact_mod_cast (show 1 ≤ base (h+1) by unfold base; exact Nat.one_le_pow _ _ (by decide))
  have hv : (base (h+1):ℝ)+14 ≤ base (h+1)*15 := by linarith
  refine (sucios hs).trans ?_
  calc
    _ ≤ (14901*(base (h+1):ℝ))*(14901*base (h+1))*10002*
         ((base (h+1)*15)*(1/(2:ℝ)^(16*h))) := by
      gcongr <;> exact cota1 _
    _ = _ := by
      rw [base,Nat.cast_pow,Nat.cast_ofNat,pow_succ,c1,
        pow_mul (2:ℝ),show (1:ℝ)/1024 = 4^3/2^16 by norm_num,div_pow,pow_right_comm 4 3]
      ring

theorem malos2 (hh : 1≤h)
    (hs : ∀ x ∈ S, x < 2^base (h+1) ∧ Limpio h x ∧ ¬Despejado (60*h) x) :
    harm S ≤ c2*((h:ℝ)+1)*ratio^h := by
  have hr := parametros.2.2.2.1
  have hv : 0 < 1-tasa := sub_pos.mpr parametros.2.2.2.2.1
  refine (turbios (by omega : 14≤60*h) hs).trans ?_
  calc
    _ ≤ (14901*(base (h+1):ℝ))*(2100000000*((h:ℝ)+1)*2^(h+1))*10002*
        (tasa^(60*h)/(1-tasa)) := by
      have := limite_pos h (base (h+1))
      gcongr <;> first | exact cota1 _ | exact cota2 _
    _ = _ := by
      rw [base,Nat.cast_pow,Nat.cast_ofNat,pow_succ,pow_succ,c2,ratio,
        mul_pow,show (8:ℝ) = 4*2 by norm_num,mul_pow,pow_mul]
      ring

end
#print axioms razon
#print axioms cuenta_pos
#print axioms suma
#print axioms cota1
#print axioms cota2
#print axioms malos1
#print axioms malos2
end Ritmo
