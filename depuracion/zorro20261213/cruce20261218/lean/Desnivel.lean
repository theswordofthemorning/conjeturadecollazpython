import Descuentos

/-!
  En diferencia positiva los dos hijos conservan el nivel o lo
  cambian de forma simétrica. La paridad de cada partícula se invierte
  al cambiar el bit común.
-/
namespace TresPistas
open Fuse Fuse.Linear Fuse.Couple

theorem bifurca (x y a b c d : ℕ) (hg : 0 < Nat.dist x y)
    (ha : a+b=1) (hc : c+d=1) :
    let l := Nat.dist (x+a) (y+c)
    let r := Nat.dist (x+b) (y+d)
    let i := Nat.dist x y
    (l=i ∧ r=i) ∨ (l=i-1 ∧ r=i+1) ∨ (r=i-1 ∧ l=i+1) := by
  dsimp only
  rcases lt_or_ge x y with hx|hx
  · have e1 : x+a ≤ y+c := by omega
    have e2 : x+b ≤ y+d := by omega
    rw [Nat.dist_eq_sub_of_le e1,Nat.dist_eq_sub_of_le e2,Nat.dist_eq_sub_of_le hx.le]
    omega
  have hy : y < x := by unfold Nat.dist at hg; omega
  have e1 : y+c ≤ x+a := by omega
  have e2 : y+d ≤ x+b := by omega
  rw [Nat.dist_eq_sub_of_le_right e1,Nat.dist_eq_sub_of_le_right e2,
    Nat.dist_eq_sub_of_le_right hx]
  omega

theorem dos_hijos {p q : Pt} (hg : 0 < gap p q) :
    let l := gap (adv 0 p) (adv 0 q)
    let r := gap (adv 1 p) (adv 1 q)
    let i := gap p q
    (l=i ∧ r=i) ∨ (l=i-1 ∧ r=i+1) ∨ (r=i-1 ∧ l=i+1) := by
  simp only [gap,adv_level]
  exact bifurca _ _ _ _ _ _ hg (adv_complement p) (adv_complement q)

#print axioms dos_hijos
end TresPistas
