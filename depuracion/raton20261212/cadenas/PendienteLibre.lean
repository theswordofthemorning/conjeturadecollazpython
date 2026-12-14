/- Una vez fijada la pendiente, el error es independiente del par. -/
import PrefijosSeparados
import Mathlib.Tactic.Ring
namespace Camaleonas.Subespacios
open Salidas
variable {n a s k b c : ℕ}

theorem absorber (_ha : 0<a) (hn : n≤17^(s/(6*a)+1)*b)
    (hb : b≤c*(s/(6*a)+1)) : a*n.log2≤s+a*((17*c).log2+1) := by
  let u := s/(6*a)
  have hw : u+1≤2^u := Nat.lt_two_pow_self
  have hp : 17^u≤2^(5*u) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hl : n<2^(6*u+((17*c).log2+1)) := by
    calc
      n ≤ 17^(u+1)*b := hn
      _ ≤ (17^u*17)*(c*2^u) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_left c hw))
      _ = 17^u*2^u*(17*c) := by ring
      _ ≤ 2^(5*u)*2^u*(17*c) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
      _ < 2^(6*u+((17*c).log2+1)) := by
        rw [←pow_add,show 5*u+u=6*u by omega,pow_add]
        exact Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (Nat.pow_pos (by decide))
  have he : n.log2≤6*u+((17*c).log2+1) := by
    by_cases hz : n=0
    · simp [hz,Nat.log2]
    by_contra! hf
    exact (Nat.not_le_of_lt hl) ((Nat.pow_le_pow_right (by decide) hf.le).trans
      (Nat.log2_self_le hz))
  have hd : a*(6*u)≤s := by
    rw [←mul_assoc,mul_comm a]
    exact Nat.mul_div_le _ _
  have hh := Nat.mul_le_mul_left a he
  rw [mul_add] at hh
  omega

theorem dos_origenes (hf : CotasFijas) (ha : 0<a) :
    ∃ E : ℕ, ∀ {x y b n : ℕ}, 0<x → 0<y → x<2^b → y<2^b →
      iterar n x≠iterar n y → a*(n/b).log2≤desacuerdos n x y+E := by
  obtain ⟨C,he⟩ := hf (6*a)
  refine ⟨a*((17*(C+1)).log2+1),?_⟩
  intro x y b n hx hy hb hc hn
  have hp : 1≤b := by by_contra! hw; simp [show b=0 by omega] at hb; omega
  let s := desacuerdos n x y
  let u := s/(6*a)
  have hw : n≤17^(u+1)*(b+C) :=
    (Nat.le_add_right n _).trans (cota_grupos he (by omega) hx hy hb hc hn (Nat.le_refl s))
  have hd : n/b≤17^(u+1)*(C+1) := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [mul_assoc]
    refine (Nat.div_mul_le_self n b).trans (hw.trans (Nat.mul_le_mul_left _ ?_))
    rw [add_mul,one_mul]
    have := Nat.le_mul_of_pos_right C hp
    omega
  exact absorber ha hd (Nat.le_mul_of_pos_right _ (Nat.succ_pos u))

#check dos_origenes
#print axioms absorber
#print axioms dos_origenes
end Camaleonas.Subespacios
