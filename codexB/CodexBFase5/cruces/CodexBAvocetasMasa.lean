import CodexBAvocetasDosArboles

/- Codex B · R688 · Avocetas. Una desigualdad local entre pesos enteros se propaga a todo el árbol sin pérdidas por multiplicidad. -/
namespace CodexBAvocetasMasa
open Finset
open CodexBAvocetasDosArboles

abbrev Peso := ℕ → ℕ
def masa (s : Bool) (f : Peso) (n y : ℕ) := ∑ x ∈ arbol s y n, f x
def paso (s : Bool) (f : Peso) (y : ℕ) :=
  f (2*y) + if acepta s y then f (impar s y) else 0

variable {s : Bool} {f : Peso} {a b : ℕ}

theorem valor (s : Bool) (f : Peso) (y : ℕ) : (∑ x ∈ hijos s y, f x)=paso s f y := by
  by_cases h : acepta s y
  · have e : 2*y≠impar s y := by
      unfold acepta at h
      unfold impar
      cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] at * <;> omega
    simp [hijos,h,paso,e]
  simp [hijos,h,paso]

theorem suma (s : Bool) (f : Peso) (n y : ℕ) :
    masa s f (n+1) y=∑ x ∈ arbol s y n, paso s f x := by
  rw [masa,arbol,sum_biUnion (fun _ _ _ _ t=>disjuntos s t)]
  exact Finset.sum_congr rfl (fun i _=>valor s f i)

theorem inferior (g : ∀ y, a*f y≤b*paso s f y) (n y : ℕ) :
    a^n*f y≤b^n*masa s f n y := by
  induction n with
  | zero => simp [masa,arbol]
  | succ n ih =>
    have h : a*masa s f n y≤b*masa s f (n+1) y := by
      rw [suma,masa,mul_sum,mul_sum]
      exact Finset.sum_le_sum fun i _=>g i
    rw [pow_succ',pow_succ,mul_assoc,mul_assoc]
    exact (Nat.mul_le_mul_left a ih).trans (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ h)

theorem superior (g : ∀ y, b*paso s f y≤a*f y) (n y : ℕ) :
    b^n*masa s f n y≤a^n*f y := by
  induction n with
  | zero => simp [masa,arbol]
  | succ n ih =>
    have h : b*masa s f (n+1) y≤a*masa s f n y := by
      rw [suma,masa,mul_sum,mul_sum]
      exact Finset.sum_le_sum fun i _=>g i
    rw [pow_succ,pow_succ' a,mul_assoc,mul_assoc]
    exact (Nat.mul_le_mul_left _ h).trans (by rw [mul_left_comm];exact Nat.mul_le_mul_left a ih)

end CodexBAvocetasMasa
#print axioms CodexBAvocetasMasa.valor
#print axioms CodexBAvocetasMasa.suma
#print axioms CodexBAvocetasMasa.inferior
#print axioms CodexBAvocetasMasa.superior
