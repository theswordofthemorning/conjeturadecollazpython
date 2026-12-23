import CodexBRedPorPrimerCorte
import CodexBPotencialDeCorte
import CodexBPasoPermitido

/- Codex B · Un reparto por la paridad del índice da una cota
   uniforme en todo origen y paso impar divisible por 2187. -/
namespace CodexBCuentaHastaElCorte
open Salidas (T iterar)
open CodexBRedPorPrimerCorte (sigue)
open CodexBEnsayoDeCorte (permite)
open CodexBPotencialDeCorte (W sale cota reparte)
open Finset
open scoped Classical
attribute [local irreducible] T iterar W sale permite
variable {x y m n : ℕ}

noncomputable def cuenta (n x m : ℕ) :=
  #((range (2^n)).filter (fun k=>sigue permite (x+m*k) n))

theorem dos (f : ℕ → ℕ) (n : ℕ) :
    ∑ k ∈ range (2*n), f k =
      (∑ k ∈ range n, f (2*k))+(∑ k ∈ range n, f (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ,sum_range_succ]
    omega

theorem cambia (h : 2187∣m) (x k : ℕ) :
    sigue permite (x+2*m*k) (n+1) ↔
      permite x ∧ sigue permite (T x+(m*3^(x%2))*k) n := by
  have a : permite (x+2*m*k) ↔ permite x := by
    obtain ⟨j,rfl⟩ := h
    rw [show x+2*(2187*j)*k=x+2*(2187*(j*k)) by ring]
    rw [permite,permite,Nat.add_mul_mod_self_left,
        show 2*(2187*(j*k))=2187*(2*j*k) by ring,Nat.add_mul_mod_self_left]
  rw [add_comm n,CodexBRedPorPrimerCorte.separa,show iterar 1 (x+2*m*k)=T (x+2*m*k)
    by rw [iterar,iterar],CodexBPasoPermitido.siguiente]
  have b : sigue permite (x+2*m*k) 1 ↔ permite x := by
    constructor
    · intro e
      have t := e 0 (by decide)
      rwa [iterar,a] at t
    rintro e i l
    rw [show i=0 by omega,iterar]
    exact a.mpr e
  rw [b]

theorem recurre (h : 2187∣m) (x n : ℕ) :
    cuenta (n+1) x m =
    (if permite x then cuenta n (T x) (m*3^(x%2)) else 0)+
    (if permite (x+m) then cuenta n (T (x+m)) (m*3^((x+m)%2)) else 0) := by
  have b (z : ℕ) :
      (∑ k ∈ range (2^n), if sigue permite (z+2*m*k) (n+1) then 1 else 0) =
      if permite z then cuenta n (T z) (m*3^(z%2)) else 0 := by
    by_cases g : permite z
    · rw [ite_eq_left g,cuenta,card_filter]
      apply sum_congr rfl
      intro k _
      simp only [cambia h,g,true_and]
    simp only [cambia h,g,false_and,ite_false,sum_const_zero]
  rw [←b,←b,cuenta,card_filter,pow_succ' 2,dos]
  congr 1
  · apply sum_congr rfl
    intro k _
    rw [show x+m*(2*k)=x+2*m*k by ring]
  apply sum_congr rfl
  intro k _
  rw [show x+m*(2*k+1)=x+m+2*m*k by ring]

theorem cota_indice (n : ℕ) (h : 2187∣m) (a : m%2=1) (x : ℕ) :
    1000*25^n*cuenta n x m≤47^n*W x := by
  induction n generalizing x m with
  | zero =>
    have e : cuenta 0 x m≤1 := by
      exact (card_filter_le _ _).trans (by rw [card_range,pow_zero])
    rw [pow_zero,pow_zero,mul_one,one_mul]
    exact (Nat.mul_le_mul_left 1000 e).trans (by rw [mul_one];exact (cota x).1)
  | succ n ih =>
    have b (z : ℕ) :
        1000*25^n*(if permite z then cuenta n (T z) (m*3^(z%2)) else 0)≤47^n*sale z := by
      by_cases p : permite z
      · rw [sale,ite_eq_left p,ite_eq_left p]
        have u : (m*3^(z%2))%2=1 := by
          rcases Nat.mod_two_eq_zero_or_one z with r|r <;> rw [r] <;> norm_num <;> omega
        exact ih (dvd_mul_of_dvd_left h _) u _
      rw [ite_eq_right p,mul_zero]
      exact Nat.zero_le _
    rw [recurre h,pow_succ,pow_succ]
    calc
      _ = 25*(1000*25^n*(if permite x then cuenta n (T x) (m*3^(x%2)) else 0)+
          1000*25^n*(if permite (x+m) then cuenta n (T (x+m)) (m*3^((x+m)%2)) else 0)) := by ring
      _ ≤ 25*(47^n*sale x+47^n*sale (x+m)) := Nat.mul_le_mul_left 25 (Nat.add_le_add (b x) (b (x+m)))
      _ = 47^n*(25*(sale x+sale (x+m))) := by ring
      _ ≤ 47^n*(47*W x) := Nat.mul_le_mul_left _ (reparte h a x)
      _ = _ := by ring

end CodexBCuentaHastaElCorte
#print axioms CodexBCuentaHastaElCorte.recurre
#print axioms CodexBCuentaHastaElCorte.cota_indice
