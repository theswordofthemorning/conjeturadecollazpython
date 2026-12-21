import Mathlib.Data.Nat.Multiplicity

/- Las tres interfaces usadas con multiplicidad natural. -/
theorem multiplicity_choose' {p n k b : ℕ} [hp : Fact p.Prime] (h : Nat.log p (n+k) < b) :
    multiplicity p ((n+k).choose k) =
    ((Finset.Ico 1 b).filter (fun i => p^i ≤ k % p^i + n % p^i)).card := by
  have d : FiniteMultiplicity p ((n+k).choose k) :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one,Nat.choose_pos (by omega)⟩
  exact ENat.natCast_inj.mp (d.emultiplicity_eq_multiplicity.symm.trans (hp.out.emultiplicity_choose' h))

theorem multiplicity_factorial {p n b : ℕ} [hp : Fact p.Prime] (h : Nat.log p n < b) :
    multiplicity p n.factorial = ∑ i ∈ Finset.Ico 1 b, n / p^i := by
  have d : FiniteMultiplicity p n.factorial :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one,Nat.factorial_pos n⟩
  exact ENat.natCast_inj.mp (d.emultiplicity_eq_multiplicity.symm.trans (hp.out.emultiplicity_factorial h))

theorem Nat.multiplicity_mul {p a b : ℕ} [hp : Fact p.Prime] (ha : a ≠ 0) (hb : b ≠ 0) :
    multiplicity p (a*b) = multiplicity p a + multiplicity p b :=
  _root_.multiplicity_mul hp.out.prime
    (Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one,Nat.pos_of_ne_zero (mul_ne_zero ha hb)⟩)

#print axioms multiplicity_choose'
#print axioms multiplicity_factorial
#print axioms Nat.multiplicity_mul
