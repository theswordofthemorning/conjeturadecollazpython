/- La parte que depende de la entrada se cancela al comparar dos
   normalizaciones sucesivas. Sólo quedan enteros de tamaño controlado. -/
import VentanaMovil
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
namespace Camaleonas.Movil
open Salidas TresUnos
variable {d x : ℕ} {E : ℤ}

theorem paso_lineal (x : ℕ) : 2*(T x:ℤ) = 3^(x%2)*(x:ℤ)+↑(x%2) := by
  unfold T
  split
  next h => rw [h,pow_zero]; omega
  next h => rw [show x%2=1 by omega,pow_one]; omega

theorem resto (d x : ℕ) :
    (salto d x-divisor d x*x).natAbs ≤ 3^d := by
  have hr : ∀ a y : ℕ, ∃ b : ℕ, 2^a*iterar a y=3^peso a y*y+b ∧ b+2^a≤3^a := by
    intro a
    induction a with
    | zero => intro y; exact ⟨0,by simp [iterar,peso],by decide⟩
    | succ a ih =>
      intro y
      obtain ⟨b,hb,hl⟩ := ih (T y)
      have hv := Nat.pow_le_pow_right (by decide : 0<3) (PasoGiro.longitud_peso a (T y))
      have hu := Nat.mul_le_mul_left (3^peso a (T y)) (show y%2≤1 by omega)
      have he : 2*T y = 3^(y%2)*y+y%2 := by exact_mod_cast paso_lineal y
      refine ⟨3^peso a (T y)*(y%2)+2*b,?_,?_⟩
      · rw [iterar,pow_succ',mul_assoc,hb,peso,pow_add]
        linear_combination (norm := ring) 3^peso a (T y)*he
      · rw [pow_succ,pow_succ]; omega
  obtain ⟨b,hb,hl⟩ := hr d x
  have he : (2:ℤ)^d*iterar d x=3^peso d x*(x:ℤ)+b := by exact_mod_cast hb
  rw [salto,divisor,mul_sub,he,sub_mul]
  rw [show (3:ℤ)^peso d x*x+b-2^d*x-(3^peso d x*x-2^d*x) = b by ring]
  rw [Int.natAbs_natCast]
  exact le_trans (Nat.le_add_right _ _) hl

def normal (E : ℤ) (d x : ℕ) := E/divisor d x * salto d x
def error (E : ℤ) (d x : ℕ) := 2*normal E d (T x)-3^(x%2)*normal E d x

theorem normal_ne (he : E≠0) (hm : divisor d x ∣ E) (hx : x≠iterar d x) :
    normal E d x≠0 := by
  have hf : E/divisor d x≠0 := by
    intro hz
    have := Int.ediv_mul_cancel hm
    rw [hz,zero_mul] at this
    exact he this.symm
  exact mul_ne_zero hf (mul_ne_zero (by positivity) (by omega))

theorem normal_cerca (he : E≠0) (hm : divisor d x ∣ E) :
    (normal E d x-E*x).natAbs≤E.natAbs*3^d := by
  have hb : (E/divisor d x).natAbs≤E.natAbs :=
    Int.natAbs_le_of_dvd_ne_zero ⟨_,(Int.ediv_mul_cancel hm).symm⟩ he
  have hv := Nat.mul_le_mul hb (resto d x)
  rw [← Int.natAbs_mul,mul_sub,← mul_assoc _ (divisor d x),Int.ediv_mul_cancel hm] at hv
  exact hv

theorem sin_error (E : ℤ) (h : x%2=iterar d x%2) : error E d x=0 := by
  have ht := paso_lineal (iterar d x)
  rw [←h] at ht
  have hi : 2*((T (iterar d x):ℤ)-T x)=3^(x%2)*((iterar d x:ℤ)-x) := by
    rw [mul_sub,ht,paso_lineal,mul_sub]; ring
  unfold error normal salto
  rw [mismo_divisor h,correr]
  apply sub_eq_zero.mpr
  rw [← mul_assoc _ ((2:ℤ)^d) (↑(T (iterar d x))-↑(T x)),mul_left_comm 2,
    hi]
  ring

theorem cota_error (he : E≠0) (hm : divisor d x ∣ E) (hu : divisor d (T x) ∣ E) :
    (error E d x).natAbs ≤ 6*(E.natAbs*3^d) := by
  have ha := normal_cerca he hm
  have hb := normal_cerca he hu
  have hc : (3:ℤ)^(x%2) ≤ 3 := by
    rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> simp [h]
  have hi : error E d x=2*(normal E d (T x)-E*T x) -
      3^(x%2)*(normal E d x-E*x) + E*↑(x%2) := by
    unfold error
    linear_combination E * paso_lineal x
  rw [hi]
  apply le_trans (Int.natAbs_add_le ..)
  apply le_trans (Nat.add_le_add_right (Int.natAbs_sub_le ..) _)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow]
  have hp : (3:ℕ)^(x%2)≤3 := by exact_mod_cast hc
  have hz : E.natAbs≤E.natAbs*3^d := Nat.le_mul_of_pos_right _ (by positivity)
  have hf := Nat.mul_le_mul_left E.natAbs (show x%2≤1 by omega)
  have hv := Nat.mul_le_mul hp ha
  rw [Int.natAbs_natCast]
  norm_num
  omega

#print axioms sin_error
#print axioms cota_error
end Camaleonas.Movil
