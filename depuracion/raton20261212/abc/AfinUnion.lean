/- Término afín, incluido el paso por un hueco con p impares.
   Se usa la misma T y el mismo peso que en RozierVerificado. -/
import PrecioUnion
import BaseGiros
namespace Camaleonas.Uniones
open Salidas TresUnos PasoGiro
variable {h x : ℕ}

def aditivo (d x : ℕ) : ℤ := (2:ℤ)^d*iterar d x-3^peso d x*x
def pendiente (h x : ℕ) : ℤ := (3:ℤ)^peso h x-2^h
def escala (g p : ℕ) : ℕ := 2^(g-p)*3^p

theorem error_afin (d x : ℕ) : (aditivo d x).natAbs≤escala d (peso d x) := by
  induction d generalizing x with
  | zero => simp [aditivo,peso,iterar,escala]
  | succ d ih =>
    let p := peso d (T x)
    have hi := ih (T x)
    have ha : p≤d := longitud_peso _ _
    by_cases he : x%2=0
    · have ht : 2*(T x:ℤ)=x := by exact_mod_cast (show 2*T x=x by unfold T; split <;> omega)
      have hu : aditivo (d+1) x=2*aditivo d (T x) := by
        unfold aditivo
        rw [iterar,peso,he,add_zero,pow_succ]
        linear_combination (3:ℤ)^p * ht
      rw [hu,Int.natAbs_mul,peso,he,add_zero]
      unfold escala
      rw [show d+1-peso d (T x)=d-p+1 by unfold p at *; omega,pow_succ',mul_assoc]
      exact Nat.mul_le_mul_left 2 hi
    · have ho : x%2=1 := by omega
      have ht : 2*(T x:ℤ)=3*x+1 := by exact_mod_cast
        (show 2*T x=3*x+1 by unfold T; split <;> omega)
      have hu : aditivo (d+1) x=2*aditivo d (T x)+3^p := by
        unfold aditivo p
        rw [iterar,peso,ho,pow_succ,pow_succ 3]
        linear_combination (3:ℤ)^peso d (T x) * ht
      rw [hu,peso,ho]
      refine (Int.natAbs_add_le _ _).trans ?_
      rw [Int.natAbs_pow,Int.natAbs_mul]
      have hj : 3^p≤escala d p := Nat.le_mul_of_pos_left _ (by positivity)
      rw [escala, Nat.add_sub_add_right,pow_succ,←mul_assoc]
      change 2*(aditivo d (T x)).natAbs+3^p≤escala d p*3
      change (aditivo d (T x)).natAbs≤escala d p at hi
      omega

theorem escala_corta (g x : ℕ) : escala g (peso g x)≤3^g := by
  have ht := Nat.mul_le_mul_right (3^peso g x)
    (Nat.pow_le_pow_left (by decide : 2≤3) (g-peso g x))
  rw [←pow_add,Nat.sub_add_cancel (longitud_peso g x)] at ht
  exact ht

theorem error_corto (d x : ℕ) : (aditivo d x).natAbs≤3^d :=
  (error_afin _ _).trans (escala_corta _ _)

theorem pendiente_corta (h x : ℕ) : (pendiente h x).natAbs≤3^h := by
  have hp : (3:ℤ)^peso h x≤3^h :=
    pow_le_pow_right₀ (by norm_num) (longitud_peso h x)
  have hu : (2:ℤ)^h≤3^h := by gcongr; norm_num
  have h1 : (0:ℤ)≤3^peso h x := by positivity
  have h2 : (0:ℤ)≤2^h := by positivity
  have hb : ((3^h:ℕ):ℤ)=(3:ℤ)^h := by push_cast; rfl
  unfold pendiente; omega

theorem pendiente_no_nula (hh : 0<h) (x : ℕ) : pendiente h x≠0 := by
  obtain ⟨a,ha⟩ := (show Odd (3:ℤ) by decide).pow (n:=peso h x)
  obtain ⟨b,hb⟩ := (show (2:ℤ) ∣ 2^h from dvd_pow_self _ hh.ne')
  unfold pendiente; omega

#print axioms error_afin
#print axioms pendiente_corta
#print axioms pendiente_no_nula
end Camaleonas.Uniones
