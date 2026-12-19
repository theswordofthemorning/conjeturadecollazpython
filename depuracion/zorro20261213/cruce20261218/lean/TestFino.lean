import Extremos
import SumaCapas

/-!
  Uso del nuevo saldo con las tres capas de déficit. Se conserva la
  definición Fraction y la conversión de Bounds de Rahil Banthia.
-/
namespace Capas.Energia
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Descent.Record

theorem fraccion {R : ℕ} {v A : ℝ}
    (hr : R ≤ 640) (hv : v ≤ 1) (hb : BandCost (fun x => ¬Enters R x) A)
    (h : A + 0.535003 < 4315.2 * (1 - v)) : Fraction R v := by
  have hf := stable_enters hr
  obtain ⟨q,ht⟩ := stable_density hf.neg
  refine ⟨1 - q,?_,lanes hf (complement_limit ht)⟩
  have hh := libros hf.neg ht hb
  by_contra! hc
  have hq : 0 ≤ q := by linarith only [hc,hv]
  linarith only [hc,hh,h,mul_le_mul_of_nonneg_right kappa_strict.le hq]

def Test (n k d : ℕ) : Prop :=
  10^9 * (546003 * base (n+3+k) + 1000000 * entero n k) <
      4315200000 * d * base (n+3+k)

instance (n k d : ℕ) : Decidable (Test n k d) := by unfold Test; infer_instance

theorem certificado {n k d : ℕ} (hn : 16 ≤ n+4) (hu : n+4 ≤ 640)
    (hk : n+3+k ≤ 1024) (h : Test n k d) :
    Fraction (n+4) ((10^9-(d : ℝ))/10^9) := by
  refine fraccion hu (by have := Nat.cast_nonneg (α:=ℝ) d; linarith)
    (presupuesto k hn) ?_
  rw [valor _ _ hk]
  have hp : (0 : ℝ) < base (n+3+k) := by unfold base; positivity
  have e : (10:ℝ)^9 * (546003 * (base (n+3+k):ℝ) + 1000000 * (entero n k:ℝ)) <
      4315200000 * d * (base (n+3+k):ℝ) := by
    unfold Test at h
    exact_mod_cast h
  field_simp
  linarith only [e]

#print axioms fraccion
#print axioms certificado
end Capas.Energia
