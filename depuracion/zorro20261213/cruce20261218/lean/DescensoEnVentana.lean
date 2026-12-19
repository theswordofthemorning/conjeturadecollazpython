import PatronComun

/-!
  En un recorrido ordinario a escala logarítmica, todas las ventanas
  largas terminan por debajo de su propio inicio. Al mismo tiempo,
  ninguna activa el criterio de Camaleonas por número de tramos.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}

theorem factor_baja (hn : 21≤n) (hq : 5*j≤3*n) : 3^j*2 ≤ 2^n := by
  have ht : 27^n * 32 ≤ 32^n := by
    clear hq
    induction n,hn using Nat.le_induction with
    | base => decide +kernel
    | succ n _ ih =>
      rw [pow_succ,pow_succ,mul_right_comm]
      exact Nat.mul_le_mul ih (by decide)
  have e : (3^j*2)^5 ≤ (2^n)^5 := by
    rw [mul_pow,←pow_mul,mul_comm j,←pow_mul (2:ℕ),Nat.mul_comm n]
    apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<3) hq))
    rw [pow_mul,pow_mul]
    exact ht
  exact le_of_not_gt fun a => (Nat.pow_lt_pow_left a (by decide : 5≠0)).not_ge e

theorem baja (hx : 2^n≤x) (hn : 21≤n) (hq : 5*Reinicios.peso n x≤3*n) :
    iterar n x < x := by
  have hc := CuatroImpares.cota_peso n x
  have hp := RedondeoSeis.cota (m:=x) (d:=n-Reinicios.peso n x) (by omega :
    n=Reinicios.peso n x+(n-Reinicios.peso n x))
  have hl := Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le n (Reinicios.peso n x))
  have he : 2^n*(iterar n x+1) ≤ 2^n*x := by
    refine hp.trans ((Nat.mul_le_mul_left _ (show x+2^(n-Reinicios.peso n x)≤2*x
      by omega)).trans ?_)
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (factor_baja hn hq)
  exact Nat.le_of_mul_le_mul_left he (by positivity)

def suficienteLargo (k n : ℕ) := 21≤n ∧ 200*Real.log ((k:ℝ)+1) ≤ n

theorem Patron.bajan (h : Patron k x) (hx : 2^k≤x)
    (hn : suficienteLargo k n) (ht : i+n≤k) :
    let z := iterar i x
    iterar (i+n) x < z ∧ 400*Camaleonas.tramos n z ≤ 161*n+350 := by
  obtain ⟨ha,hb⟩ := hn
  obtain ⟨hq,_,hm,_⟩ := h.ventanas (by omega) ht
  have hr : margen k n ≤ (n:ℝ)/10 := by
    rw [margen,Real.sqrt_le_left (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) n)]
  have hu : 5*Reinicios.peso n (iterar i x) ≤ 3*n := by
    have : 5*(Reinicios.peso n (iterar i x):ℝ) ≤ 3*(n:ℝ) := by
      linarith only [hr,(abs_lt.mp hq).2]
    exact_mod_cast this
  have hz : 2^n ≤ iterar i x := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2^i by positivity)
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by decide) ht).trans (hx.trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Precio.inferior i x)))
  dsimp only
  rw [tirada]
  refine ⟨baja hz ha hu,?_⟩
  have hv : 400*(Camaleonas.tramos n (iterar i x):ℝ) ≤ 161*(n:ℝ)+350 := by
    have h1 : (21:ℝ)≤n := by exact_mod_cast ha
    linarith only [h1,hm,hr,mul_le_mul_of_nonneg_left tasaC.2.2.le (Nat.cast_nonneg (α:=ℝ) n)]
  exact_mod_cast hv

#print axioms factor_baja
#print axioms baja
#print axioms Patron.bajan
end
end Baile
