import Ocupacion
import Level.Descent.Coupling.Holding
import Mathlib.NumberTheory.Multiplicity

/-!
  Ratón y Leonas. Presupuesto de las demoras excepcionales cuando una
  diferencia par tiene muchos factores 2. El recargo en j es la valuación
  de j sin su primera unidad. Se integra dos veces su desviación de 1/2.
-/
namespace TresPistas
open Fuse Fuse.Linear Finset

def recargo (j : ℕ) := padicValNat 2 j - 1
def suma (n : ℕ) := ∑ i ∈ range n, recargo (i+1)
def aumento (n : ℕ) := 2*n + 2 - 4*suma n
def reserva (n : ℕ) := ∑ i ∈ range n, aumento i

theorem impar_rec (n : ℕ) : recargo (2*n+1) = 0 := by
  have e : padicValNat 2 (2*n+1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  simp [recargo,e]

theorem par_rec (n : ℕ) : recargo (2*n) = padicValNat 2 n := by
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [recargo,h]
  rw [recargo,padicValNat.mul (by decide) h.ne',padicValNat_self]
  omega

theorem media_suma (n : ℕ) : suma (2*n) = padicValNat 2 n.factorial := by
  induction n with
  | zero => simp [suma]
  | succ n ih =>
    rw [Nat.mul_succ,suma,sum_range_succ,sum_range_succ,impar_rec,add_zero]
    rw [show 2*n+1+1=2*(n+1) by omega,par_rec,←suma,ih]
    rw [Nat.factorial_succ,padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)]
    exact Nat.add_comm _ _

theorem limite_suma (n : ℕ) : 2*suma n ≤ n := by
  have := padicValNat_factorial_le 2 (n/2)
  have h := media_suma (n/2)
  rcases Nat.mod_two_eq_zero_or_one n with he|he
  · rw [show 2*(n/2)=n by omega] at h
    omega
  have e : suma (2*(n/2)+1)=suma (2*(n/2)) := by rw [suma,sum_range_succ,impar_rec,add_zero]; rfl
  rw [show 2*(n/2)+1=n by omega] at e
  omega

theorem limite_recargo (j : ℕ) : recargo j ≤ j := by
  cases j with
  | zero => simp [recargo]
  | succ j =>
    have h := limite_suma (j+1)
    rw [suma,sum_range_succ] at h
    omega

theorem reserva_inc (j : ℕ) : reserva (j+1) = reserva j + aumento j :=
  sum_range_succ _ _

theorem reserva_min (j : ℕ) : j ≤ reserva j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have := limite_suma j
    rw [reserva_inc,aumento]
    omega

theorem curvatura (j : ℕ) :
    reserva j + reserva (j+2) + 4*recargo (j+1) = 2*reserva (j+1) + 2 := by
  have h := limite_suma j
  have h' := limite_suma (j+1)
  rw [reserva_inc (j+1),reserva_inc j,aumento,aumento]
  have hs : suma (j+1) = suma j + recargo (j+1) := sum_range_succ _ _
  omega

theorem cota_credito (t a : ℕ) (d : ℤ) {u : ℕ} (hu : ¬ 2^u ∣ a) :
    holdCredit t a d ≤ u := by
  induction u generalizing a d t with
  | zero => simp at hu
  | succ u ih =>
    cases t with
    | zero => simp [holdCredit]
    | succ t =>
      rw [holdCredit]
      split
      · rename_i he
        split
        · apply Nat.succ_le_succ
          apply ih
          rintro ⟨m,hm⟩
          apply hu
          exact ⟨m,by rw [pow_succ',mul_assoc,←hm]; omega⟩
        · exact Nat.zero_le _
      · exact Nat.succ_le_succ (Nat.zero_le _)

theorem potencia_par (j : ℕ) (hj : j ≠ 0) :
    padicValNat 2 (3^(2*j)-1) = 3 + padicValNat 2 j := by
  have e := padicValNat.pow_two_sub_one (x:=3) (by decide) (by decide)
    (Nat.mul_ne_zero (by decide : 2≠0) hj) (even_two_mul j)
  have h4 : padicValNat 2 (3 + 1) = 2 := padicValNat.prime_pow (p:=2) 2
  have h2 : padicValNat 2 (3 - 1) = 1 := padicValNat.prime_pow (p:=2) 1
  rw [h4,h2,padicValNat.mul (by decide) hj,padicValNat_self] at e
  omega

theorem limite_par (j : ℕ) (d : ℤ) :
    hld (2*j) d ≤ 5 + recargo j := by
  rcases Nat.eq_zero_or_pos j with h|h
  · simp [hld,h]
  have hn : 0 < 2*j := by omega
  rw [hld,ite_eq_right hn.ne']
  apply cota_credito
  have hp : 1 < (3:ℕ)^(2*j) := one_lt_pow₀ (by decide) hn.ne'
  rw [padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hp),potencia_par j h.ne',recargo]
  omega

#print axioms limite_suma
#print axioms limite_recargo
#print axioms reserva_min
#print axioms curvatura
#print axioms cota_credito
#print axioms limite_par
end TresPistas
