import Deslizantes

/-!
  Si dos apariciones de longitud d se solapan en seis entradas, tienen
  la misma fase en todo el solape. Cada comienzo intermedio también sirve.
-/
namespace Baile.Solape
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}
open PuenteFases (F referencia)
variable {u v z h l : ℕ}

theorem inyectiva : ∀ a∈fases, ∀ b∈fases, F a=F b → a=b := by decide +kernel

theorem anterior : ∀ b∈fases, ∃ a∈fases, F a=b := by decide +kernel

theorem adelante (k a : ℕ) : referencia (k+1) a = F (referencia k a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => exact ih (F a)

theorem parte (i j x a : ℕ) :
    Sigue (i+j) x a ↔ Sigue i x a ∧ Sigue j (iterar i x) (referencia i a) := by
  induction i generalizing x a with
  | zero => simp [Sigue,iterar,referencia]
  | succ i ih => rw [Nat.succ_add,Sigue,ih,Sigue,iterar,referencia,and_assoc]

theorem acorta (h : Sigue d x a) (hi : i≤d) : Sigue i x a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  exact ((parte ..).mp h).1

theorem residual (h : Sigue d x a) (hi : i+j≤d) :
    Sigue j (iterar i x) (referencia i a) :=
  ((parte ..).mp (acorta h hi)).2

theorem igual (h : Sigue d x a) : Sigue d x b ↔ a%2^d=b%2^d := by
  have he : x+a ≡ 0 [MOD 2^d] := Nat.dvd_iff_mod_eq_zero.mp ((sigue ..).mp h) |>.trans
    (Nat.zero_mod _).symm
  rw [sigue]
  constructor
  · intro hb
    have hf : x+b ≡ 0 [MOD 2^d] := (Nat.dvd_iff_mod_eq_zero.mp hb).trans (Nat.zero_mod _).symm
    exact (he.trans hf.symm).add_left_cancel' x
  intro hb
  have hf : x+b ≡ 0 [MOD 2^d] := ((show a ≡ b [MOD 2^d] from hb).add_left x).symm.trans he
  exact Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans hf (Nat.zero_mod _))

theorem sola (ha : a∈fases) (hb : b∈fases) (hu : Sigue 6 x a) (hv : Sigue 6 x b) : a=b :=
  (show ∀ a∈fases, ∀ b∈fases, a%2^6=b%2^6 → a=b by decide +kernel) a ha b hb ((igual hu).mp hv)

theorem tiene : copia d x ↔ ∃ a∈fases, Sigue d x a := by simp only [copia,sigue]

theorem une (hi : i+6≤d) (ha : a∈fases) (hu : Sigue d x a)
    (hv : copia d (iterar i x)) : Sigue (i+d) x a := by
  obtain ⟨b,hb,hv⟩ := tiene.mp hv
  have hh := sola (cerrada ha i) hb (residual hu hi) (acorta hv (show 6≤d by omega))
  exact (parte ..).mpr ⟨acorta hu (by omega),hh.symm ▸ hv⟩

theorem intermedia (hi : i+6≤d) (hj : j ≤ i) (hu : copia d x)
    (hv : copia d (iterar i x)) : copia d (iterar j x) := by
  obtain ⟨a,ha,hu⟩ := tiene.mp hu
  exact tiene.mpr ⟨_,cerrada ha j,residual (une hi ha hu hv) (by omega)⟩

theorem interna (hi : i+j≤d) (hu : copia d x) : copia j (iterar i x) := by
  obtain ⟨a,ha,hu⟩ := tiene.mp hu
  exact tiene.mpr ⟨_,cerrada ha i,residual hu hi⟩

#print axioms inyectiva
#print axioms anterior
#print axioms adelante
#print axioms parte
#print axioms acorta
#print axioms residual
#print axioms igual
#print axioms sola
#print axioms tiene
#print axioms une
#print axioms intermedia
#print axioms interna
end
end Baile.Solape
