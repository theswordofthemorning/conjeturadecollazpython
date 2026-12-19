import CuatroEsperas
import EstadoDoble

/-!
  Dos comparaciones del crédito de retorno. Para un nivel par se usa el
  mínimo de la espera completa y la cuenta de sus últimos cuatro bits.
  En nivel impar truncar una espera menos aumenta el precio esperado.
-/
namespace TresPistas
open Fuse Fuse.Linear

theorem cota_hueco (j : ℕ) (d : ℤ) :
    hld (2*j) d ≤ hueco (3^(2*j)) d + recargo j := by
  have hv : (3:ℕ)^(2*j)%8 = 1 := nueve j
  have he : (3:ℕ)^(2*j) % 16 = 1 ∨ (3:ℕ)^(2*j) % 16 = 9 := resto16 j
  have hh : (3:ℤ)^(2*j) % 16 = ((3:ℕ)^(2*j) % 16:ℕ) := by push_cast; rfl
  rw [hueco,hh]
  split
  · rename_i h
    have hc := corto_par j d (u:=0) (by decide)
      (by rw [Nat.dvd_iff_mod_eq_zero]; norm_num; omega) h
    omega
  split
  · rename_i h
    have hc := corto_par j d (u:=1) (by decide)
      (by rw [Nat.dvd_iff_mod_eq_zero]; norm_num; omega) h
    omega
  split
  · rename_i h
    have hc := corto_par j d (u:=2) (by decide)
      (by rw [Nat.dvd_iff_mod_eq_zero]; norm_num; omega) h
    omega
  split
  · rename_i h
    unfold hld
    split
    · omega
    refine le_trans (cota_credito _ _ _ (u:=4) ?_) (Nat.le_add_right ..)
    have hm : (3:ℕ)^(2*j)%16=9 := by exact_mod_cast h
    have helper (v : ℕ) (hm : v%16=9) : ¬ 2^4 ∣ v-1 := by omega
    exact helper _ hm
  split
  · rename_i h
    have hc := corto_par j d (u:=3) (by decide)
      (by rw [Nat.dvd_iff_mod_eq_zero]; norm_num; omega) h
    omega
  exact limite_par j d

theorem hueco_le (a d : ℤ) : hueco a d ≤ 5 := by
  unfold hueco
  split_ifs <;> decide

theorem pasa_le (a d : ℤ) : pasa a d ≤ 10 :=
  Nat.add_le_add (hueco_le _ _) (hueco_le _ _)

theorem J_le (a d : ℤ) (n : ℕ) : J a n d ≤ 2^n*10 := by
  induction n generalizing d with
  | zero =>
    rw [J]
    split
    · decide
    exact pasa_le a d
  | succ n ih =>
    rw [J]
    split
    · rw [pow_succ',mul_assoc,two_mul]
      exact Nat.add_le_add (ih _) (ih _)
    exact Nat.mul_le_mul_left _ (pasa_le a d)

theorem J_baja (a d : ℤ) (n : ℕ) : J a (n+1) d ≤ 2*J a n d := by
  induction n generalizing d with
  | zero =>
    simp only [J]
    split
    · simpa only [J,pow_zero,one_mul,two_mul] using (Nat.add_le_add (J_le a (d/2) 0) (J_le a ((3*d+1-3*a)/2) 0))
    exact le_rfl
  | succ n ih =>
    rw [J]
    conv_rhs => rw [J]
    split
    · rw [mul_add]
      exact Nat.add_le_add (ih _) (ih _)
    rw [pow_succ' _ (n+1),mul_assoc]

theorem J_espera {a d : ℤ} (hd : d%2=0) :
    J a 4 (d/2) + J a 4 ((3*d+1-3*a)/2) ≤ 2*J a 4 d := by
  have h := J_baja a d 4
  rwa [J,ite_eq_left hd] at h

theorem J_salida {a d : ℤ} (hd : d%2≠0) :
    J a 4 d = 16*(hueco a ((d-a)/2) + hueco (9*a) ((3*d+1)/2)) := by
  rw [J,ite_eq_right hd]
  rfl

#print axioms cota_hueco
#print axioms J_le
#print axioms J_baja
#print axioms J_espera
#print axioms J_salida
end TresPistas
