/- Se conservan las tres orientaciones de la suma. El divisor común
   se retira también del término de la unión. -/
import RozierDesdeABC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
open OAI.NumberTheory.ABC

namespace Camaleonas.Uniones
variable {a b c u v i j : ℕ}

def Suma (a b c : ℕ) := a+b=c ∨ a+c=b ∨ b+c=a

theorem signos (s t : ℤ) : Suma s.natAbs t.natAbs (s-t).natAbs := by
  unfold Suma; omega

theorem dividir (hs : Suma a b c) (ha : 0<a) :
    ∃ g x y z : ℕ, 0<g ∧ a=g*x ∧ b=g*y ∧ c=g*z ∧ x.Coprime y ∧ Suma x y z := by
  let g := a.gcd b
  have hg : 0<g := Nat.gcd_pos_of_pos_left b ha
  have hu : g∣c := by
    have h1 := Nat.gcd_dvd_left a b
    have h2 := Nat.gcd_dvd_right a b
    rcases hs with h|h|h
    · rw [←h]; exact dvd_add h1 h2
    · exact (Nat.dvd_add_right h1).mp (h.symm ▸ h2 : a.gcd b∣a+c)
    · exact (Nat.dvd_add_right h2).mp (by rw [h]; exact h1)
  have h1 : a=g*(a/g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have h2 : b=g*(b/g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have h3 : c=g*(c/g) := (Nat.mul_div_cancel' hu).symm
  refine ⟨g,a/g,b/g,c/g,hg,h1,h2,h3,Nat.coprime_div_gcd_div_gcd hg,?_⟩
  rcases hs with h|h|h
  · left; apply Nat.mul_left_cancel hg; rw [mul_add,←h1,←h2,←h3,h]
  · right; left; apply Nat.mul_left_cancel hg; rw [mul_add,←h1,←h2,←h3,h]
  · right; right; apply Nat.mul_left_cancel hg; rw [mul_add,←h1,←h2,←h3,h]

theorem radical_union (ha : a ∣ 3^i*u) (hb : b ∣ 2^j*v) (hc : 0<c)
    (hu : 0<u) (hv : 0<v) :
    radical (a*b*c)≤6*u*v*c := by
  have hsub : (a*b*c).primeFactors ⊆ (6*u*v*c).primeFactors := by
    intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    apply h.mem_primeFactors _ (by positivity)
    rw [show 6=3*2 by decide,h.dvd_mul,h.dvd_mul,h.dvd_mul,h.dvd_mul]
    rcases h.dvd_mul.mp hd with hs|hs
    · rcases h.dvd_mul.mp hs with hx|hy
      · rcases h.dvd_mul.mp (hx.trans ha) with h3|hh
        · exact .inl (.inl (.inl (.inl (h.dvd_of_dvd_pow h3))))
        exact .inl (.inl (.inr hh))
      · rcases h.dvd_mul.mp (hy.trans hb) with h2|hh
        · exact .inl (.inl (.inl (.inr (h.dvd_of_dvd_pow h2))))
        exact .inl (.inr hh)
    exact .inr hs
  exact Nat.le_of_dvd (by positivity) (dvd_trans
    (Finset.prod_dvd_prod_of_subset _ _ id hsub) (Nat.prod_primeFactors_dvd _))

#print axioms signos
#print axioms dividir
#print axioms radical_union
end Camaleonas.Uniones
