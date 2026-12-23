import CodexBExpansionLocal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- Codex B · Se pueden sumar desigualdades de preimagen sobre
   conjuntos finitos arbitrarios. Al tener cada entero una sola
   imagen por T, los hijos de padres diferentes no se repiten. -/
namespace CodexBSumaInversa
open Finset
open Salidas (T)
open CodexBExpansionLocal (bueno sirve)
attribute [local irreducible] T
variable {z x y : ℕ} {s r : Finset ℕ} {V : ℕ → ℝ} {q : ℝ}

def credito (V : ℕ → ℝ) (x : ℕ) := if bueno x then V x else 0
def izq (z : ℕ) := 2*z
def der (z : ℕ) := (2*z-1)/3
def crece (V : ℕ → ℝ) (q : ℝ) := ∀ z, z%3≠0 →
  q*V z ≤ credito V (izq z) + if z%3=2 then credito V (der z) else 0
def amplia (s r : Finset ℕ) :=
  ∀ z∈s, ∀ y, bueno y → T y=z → y∈r
def hijos (z : ℕ) :=
  (if z%3=2 then ({izq z,der z} : Finset ℕ) else {izq z}).filter bueno
def previo (s : Finset ℕ) := s.biUnion hijos

theorem entrada (g : x∈hijos z) : bueno x ∧ T x=z := by
  obtain ⟨v,h⟩ := mem_filter.mp g
  refine ⟨h,?_⟩
  unfold izq der at v
  split at v
  · rw [mem_insert,mem_singleton] at v
    rw [T]
    split <;> omega
  rw [mem_singleton] at v
  rw [T]
  split <;> omega

theorem recoge (V : ℕ → ℝ) (z : ℕ) :
    ∑ x ∈ hijos z, V x =
      credito V (izq z) + if z%3=2 then credito V (der z) else 0 := by
  rw [hijos,sum_filter]
  by_cases a : z%3=2
  · rw [ite_eq_left a,ite_eq_left a,sum_insert,sum_singleton]
    · rfl
    simp only [mem_singleton,izq,der]
    omega
  rw [ite_eq_right a,ite_eq_right a,sum_singleton,add_zero]
  rfl

theorem distintos (h : z≠y) : Disjoint (hijos z) (hijos y) :=
  disjoint_left.mpr (fun _ p t=>h ((entrada p).2.symm.trans (entrada t).2))

theorem suma (e : crece V q) (a : ∀ z∈s, z%3≠0) :
    q*(∑ z ∈ s, V z) ≤ ∑ y ∈ previo s, V y := by
  rw [mul_sum,previo,sum_biUnion]
  · exact sum_le_sum (fun z g=>by rw [recoge];exact e z (a z g))
  exact fun _ _ _ _ f=>distintos f

theorem incluye (b : amplia s r) : previo s ⊆ r := by
  intro x g
  obtain ⟨z,f,v⟩ := mem_biUnion.mp g
  exact b z f x (entrada v).1 (entrada v).2

theorem total (v : ∀ x, 0≤V x) (e : crece V q) (a : ∀ z∈s, z%3≠0)
    (b : amplia s r) : q*(∑ z ∈ s, V z) ≤ ∑ y ∈ r, V y :=
  (suma e a).trans (sum_le_sum_of_subset_of_nonneg (incluye b) (fun _ _ _=>v _))

theorem libres (s : Finset ℕ) : ∀ y∈previo s, y%3≠0 := by
  intro x h
  obtain ⟨_,_,g⟩ := mem_biUnion.mp h
  exact (sirve (entrada g).1).1

end CodexBSumaInversa
#print axioms CodexBSumaInversa.suma
#print axioms CodexBSumaInversa.total
#print axioms CodexBSumaInversa.libres
