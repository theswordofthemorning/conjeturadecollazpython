import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Bounds

/- Codex B · Limpiar denominadores con coste a lo sumo 4^n.
   Al pasar de la mitad superior al total sólo se incorpora a lo
   sumo una potencia más por primo. Si entra, hay un acarreo. -/
namespace CodexBDenominadorComun
open Nat Finset
variable {p k n : ℕ}

theorem divide (h : 0<k) (l : k≤n) : k∣lcmUpto n :=
  Finset.dvd_lcm (f:= id) (Finset.mem_Icc.mpr ⟨h,l⟩)

theorem acarreo (u : p.Prime) (l : k≤n) (m : n≤2*k) (g : k<p^Nat.log p n)
    (z : 0<k) : 0<(n.choose k).factorization p := by
  have h := pow_log_le_self p (by omega : n≠0)
  have v : 0<Nat.log p n := by
    by_contra! f
    rw [show Nat.log p n=0 by omega,pow_zero] at g
    omega
  rw [factorization_choose u l (lt_succ_self _)]
  exact Finset.card_pos.mpr ⟨Nat.log p n,Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨v,by omega⟩,by
      rw [mod_eq_of_lt g,mod_eq_of_lt (by omega : n-k<p^Nat.log p n)]
      omega⟩⟩

theorem duplica (l : k≤n) (m : n≤2*k) (z : 0<k) :
    lcmUpto n∣lcmUpto k*n.choose k := by
  rw [←factorization_prime_le_iff_dvd (lcmUpto_ne_zero _) (mul_ne_zero (lcmUpto_ne_zero _)
    (choose_ne_zero l)),factorization_mul (lcmUpto_ne_zero _) (choose_ne_zero l)]
  intro p u
  rw [factorization_lcmUpto _ u,Finsupp.add_apply,factorization_lcmUpto _ u]
  rcases le_or_gt (p^Nat.log p n) k with a|a
  · exact (le_log_of_pow_le u.one_lt a).trans (le_add_right _ _)
  have C := acarreo u l m a z
  have f : n < p^(Nat.log p k+2) := by
    have r := Nat.lt_pow_succ_log_self u.one_lt k
    have t : k*p<p^(Nat.log p k+1)*p := Nat.mul_lt_mul_of_pos_right r u.pos
    have b := Nat.mul_le_mul_left k u.two_le
    rw [show Nat.log p k+2=Nat.log p k+1+1 by omega,pow_succ]
    omega
  have := Nat.log_lt_of_lt_pow (by omega : n≠0) f
  omega

theorem cota (n : ℕ) : lcmUpto n≤4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|n
    · simp [Nat.lcmUpto]
    by_cases t : n=0
    · subst n;norm_num [Nat.lcmUpto]
    let k := (n+2)/2
    have e : n+1≤2*k := by unfold k;omega
    have z : 0<k := by omega
    have a : k<n+1 := by unfold k;omega
    calc
      _ ≤ lcmUpto k*(n+1).choose k := le_of_dvd (Nat.mul_pos (lcmUpto_pos _)
        (Nat.choose_pos a.le)) (duplica a.le e z)
      _ ≤ 4^k*2^n := Nat.mul_le_mul (ih k a) (choose_succ_le_two_pow _ _)
      _ ≤ 4^(n+1) := by
        rw [show 4=2^2 by decide,←pow_mul,←pow_add,←pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by unfold k;omega)

end CodexBDenominadorComun
#print axioms CodexBDenominadorComun.divide
#print axioms CodexBDenominadorComun.duplica
#print axioms CodexBDenominadorComun.cota
