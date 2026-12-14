/- Término aditivo en un hueco de longitud d con p entradas impares. -/
import MezclaIntervalos
namespace Camaleonas.Huecos
open Salidas TresUnos PasoGiro

theorem afin (d x : ℕ) :
    2^d*iterar d x ≤ 3^peso d x*x+2^(d-peso d x)*3^peso d x := by
  induction d generalizing x with
  | zero => simp [iterar,peso]
  | succ d ih =>
    let p := peso d (T x)
    have hp : p≤d := longitud_peso d (T x)
    have hu := Nat.mul_le_mul_left 2 (ih (T x))
    change 2*(2^d*iterar d (T x))≤2*(3^p*T x+2^(d-p)*3^p) at hu
    rw [Nat.mul_add,mul_left_comm 2 (3^p),←mul_assoc 2 (2^(d-p))] at hu
    rw [iterar,peso,pow_succ',mul_assoc]
    rcases (show x%2=0 ∨ x%2=1 by omega) with he|he
    · have hv : 2*T x=x := by unfold T; split <;> omega
      rw [hv] at hu
      rw [he,add_zero,show d+1-peso d (T x)=(d-p)+1 by change d+1-p=_; omega,
        pow_succ' 2]
      exact hu
    · have hv : 2*T x=3*x+1 := by unfold T; split <;> omega
      rw [hv] at hu
      rw [he,show d+1-(peso d (T x)+1)=d-p by simp [p],pow_succ]
      change 2*(2^d*iterar d (T x))≤3^p*3*x+2^(d-p)*(3^p*3)
      have hd : 3^p≤2^(d-p)*3^p := Nat.le_mul_of_pos_left _ (by positivity)
      nlinarith only [hu,hd]

def coste (d x : ℕ) : ℤ := (2:ℤ)^d*iterar d x-3^peso d x*x
def factor (d x : ℕ) : ℤ := (3:ℤ)^peso d x-2^d

theorem coste_acotado (d x : ℕ) :
    |coste d x| ≤ (2:ℤ)^(d-peso d x)*3^peso d x := by
  have ha : (3:ℤ)^peso d x*x≤2^d*iterar d x := by
    exact_mod_cast Intervalos.precio d x
  rw [coste,abs_of_nonneg (sub_nonneg.mpr ha),sub_le_iff_le_add']
  exact_mod_cast afin d x

theorem coste_corto (d x : ℕ) : |coste d x| ≤ (3:ℤ)^d := by
  refine (coste_acotado d x).trans ?_
  have hd := longitud_peso d x
  calc
    _ ≤ (3:ℤ)^(d-peso d x)*3^peso d x := by gcongr; norm_num
    _ = _ := by rw [←pow_add,Nat.sub_add_cancel hd]

theorem factor_impar {h : ℕ} (hh : 0<h) (x : ℕ) : Odd (factor h x) := by
  have ho : Odd ((3:ℤ)^peso h x) := (show Odd (3:ℤ) by decide).pow
  have he : Even ((2:ℤ)^h) := even_iff_two_dvd.mpr (dvd_pow_self _ (by omega))
  exact ho.sub_even he

theorem factor_corto (h x : ℕ) : |factor h x|≤(3:ℤ)^h := by
  have hp : (3:ℤ)^peso h x≤3^h :=
    pow_le_pow_right₀ (by norm_num) (longitud_peso h x)
  have hu : (2:ℤ)^h≤3^h := by gcongr; norm_num
  have h1 : (0:ℤ)≤3^peso h x := by positivity
  have h2 : (0:ℤ)≤2^h := by positivity
  rw [factor,abs_le]
  omega

#print axioms afin
#print axioms coste_acotado
#print axioms coste_corto
#print axioms factor_impar
#print axioms factor_corto
end Camaleonas.Huecos
