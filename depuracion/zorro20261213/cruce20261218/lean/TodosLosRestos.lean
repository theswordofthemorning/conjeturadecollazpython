import MargenTernario
import SumaLateral

/-!
  La semilla fija las primeras j+1 cifras. Las marcas siguientes
  recorren el módulo auxiliar en un número lineal de decisiones.
-/
namespace Destino
open Finset CollatzLocal Narrow Compact Fold Fold.Header FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
variable {x y z u v a b c d i j k m t s r D R P B N M : ℕ}
variable {L Q e h : ℕ}

def semilla : ℕ → ℕ
  | 0 => 0
  | n+1 => semilla n + 3^n

theorem semilla_unidad (j : ℕ) : ¬3 ∣ semilla (j+1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [semilla,←Nat.dvd_add_iff_left (dvd_pow_self 3 (by omega : j+1≠0))]
    exact ih

theorem sembrar (h : Espacio m j t L) (r : ℕ) :
    Margen m j (r*L) r (semilla r) := by
  induction r with
  | zero => rw [zero_mul];exact iniciar m j
  | succ r ih =>
    simpa only [pow_zero,mul_one,Nat.succ_mul,semilla] using operar h (d:=0) (by decide) ih

def lados (m j L r : ℕ) :=
  {i∈range m | ∃ x, i ≡ x [MOD m] ∧ x ≡ semilla (j+1) [MOD 3^(j+1)] ∧
    Margen m j (r*L) r x}

theorem agrega (h : Espacio m j t L) (hr : j+1≤r) (hd : d≤1)
    (hi : i∈lados m j L r) :
    (i+3^r*2^d)%m ∈ lados m j L (r+1) := by
  obtain ⟨_,x,hx,hz,hu⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ h.positivo),x+3^r*2^d,
    (Nat.mod_modEq ..).trans (hx.add_right _),?_,?_⟩
  · have h0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 3 hr) (2^d))
    simpa only [add_zero] using hz.add h0
  rw [Nat.succ_mul]
  exact operar h hd hu

theorem cubre (h : Espacio m j t L) (hu : Nat.Coprime 3 m) (s : ℕ) :
    min (s+1) m ≤ #(lados m j L (j+1+s)) := by
  have hm := h.positivo
  induction s with
  | zero =>
    refine (min_le_left ..).trans (card_pos.mpr ⟨semilla (j+1)%m,?_⟩)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),_,
      Nat.mod_modEq ..,Nat.ModEq.refl _,sembrar h _⟩
  | succ s ih =>
    let r := j+1+s
    have hn : (lados m j L r).Nonempty := card_pos.mp ((lt_min (by omega) hm).trans_le ih)
    have hp := crece (S:=lados m j L r) hm (hu.pow_left r) (filter_subset _ _) (U:=lados m j L (r+1))
      (filter_subset _ _) hn (by
        intro i hi
        constructor
        · simpa only [pow_zero,mul_one] using agrega h (show j+1≤r by unfold r;omega)
            (by decide : 0≤1) hi
        simpa only [pow_one,Nat.mul_comm 2] using agrega h (show j+1≤r by unfold r;omega)
          (by decide : 1≤1) hi)
    change min _ _ ≤ #(lados m j L (r+1))
    change min _ _ ≤ #(lados m j L r) at ih
    omega

#print axioms semilla_unidad
#print axioms sembrar
#print axioms agrega
#print axioms cubre
end
end Destino
