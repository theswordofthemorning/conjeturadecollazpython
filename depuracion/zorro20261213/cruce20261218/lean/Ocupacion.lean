import Level.Descent.Coupling.FairTail

/-!
  Ratón y Leonas. Visitas de una misma pareja a cada diferencia positiva
  de recuentos impares. El precio de espera y la curva pertenecen al
  acoplamiento de Banthia. La función local recupera todo el tiempo de
  permanencia en un solo nivel, sin detenerse al cruzar un techo fijo.
-/
namespace Parejas
open Fuse Fuse.Linear Fuse.Couple

variable {i : ℕ} {p q : Pt}

def tarifa (i : ℕ) := 2*(fee i+1)

def localiza (i : ℕ) (p q : Pt) :=
  tarifa i * (gap p q - i) + if gap p q = i then fee i - clock p q else 0

def marca (i : ℕ) (p q : Pt) : ℕ :=
  if p ≠ q ∧ gap p q = i then 1 else 0

theorem cota (hi : 0 < i) (p q : Pt) : localiza i p q ≤ tarifa i * gap p q := by
  unfold localiza
  split
  · rename_i h
    rw [h,Nat.sub_self,mul_zero,zero_add]
    apply le_trans _ (Nat.le_mul_of_pos_right (tarifa i) hi)
    unfold tarifa
    omega
  rw [add_zero]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem igual (p q : Pt) : 2*gap p q ≤
    gap (adv 0 p) (adv 0 q) + gap (adv 1 p) (adv 1 q) := by
  have cp := adv_complement p
  have cq := adv_complement q
  unfold gap Nat.dist
  simp only [adv_level]
  omega

theorem recta (i : ℕ) (p q : Pt) :
    tarifa i * (gap p q - i) ≤ localiza i p q := Nat.le_add_right _ _

theorem espera (hg : 0 < gap p q)
    (h : gap (adv 0 p) (adv 0 q) = gap p q)
    (k : gap (adv 1 p) (adv 1 q) = gap p q) :
    clock (adv 0 p) (adv 0 q) + clock (adv 1 p) (adv 1 q) + 2 ≤ 2*clock p q := by
  obtain ⟨f,hf⟩ := curve_exists (gap p q+1) (by omega)
  have hu := score_down hf hg (Nat.lt_succ_self _)
  unfold Couple.score at hu
  rw [h,k] at hu
  have hp : 0 < price (gap p q+1) (gap p q) := by
    unfold price
    have := disc_pos (gap p q)
    positivity
  rw [← Nat.cast_le (α:=ℝ)]
  push_cast
  apply le_of_mul_le_mul_left _ hp
  linarith only [hu]

theorem paso (hi : 0 < i) (p q : Pt) :
    2*(localiza i p q + marca i p q) ≤
      localiza i (adv 0 p) (adv 0 q) + localiza i (adv 1 p) (adv 1 q) := by
  by_cases h : gap p q = i
  · have hh : marca i p q ≤ 1 := by unfold marca; split <;> omega
    have hz : localiza i p q = fee i - clock p q := by simp [localiza,h]
    rw [hz]
    by_cases he : gap (adv 0 p) (adv 0 q) = i ∧ gap (adv 1 p) (adv 1 q) = i
    · have e := espera (show 0 < gap p q by omega) (he.1.trans h.symm) (he.2.trans h.symm)
      have hc := clock_le p q
      rw [h] at hc
      simp only [localiza,he.1,he.2,Nat.sub_self,mul_zero,zero_add,ite_true]
      omega
    have hs : 1 ≤ (gap (adv 0 p) (adv 0 q) - i) + (gap (adv 1 p) (adv 1 q) - i) := by
      have := igual p q
      omega
    refine le_trans ?_ (add_le_add (recta i _ _) (recta i _ _))
    rw [← Nat.mul_add]
    apply le_trans _ (Nat.le_mul_of_pos_right _ hs)
    unfold tarifa
    omega
  have he : 2*(gap p q - i) ≤ (gap (adv 0 p) (adv 0 q) - i) +
      (gap (adv 1 p) (adv 1 q) - i) := by
    have := igual p q
    omega
  refine le_trans ?_ (add_le_add (recta i _ _) (recta i _ _))
  rw [← Nat.mul_add]
  simp only [localiza,marca,h,and_false,ite_false,add_zero]
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ he

#print axioms cota
#print axioms igual
#print axioms espera
#print axioms paso
end Parejas
