import PesoPositivo
import Level.Count.Tree.TreeNewProof

/-!
  El lema tabla adapta checked_table de R. Banthia en TreeNewProof
  (licencia en ../banthia). Conservamos el testigo para recuperar
  además el periodo y la cota de los pesos en todas las clases.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 30000
variable {F : Finset ℕ} {R C X : ℕ}
variable {T L n i b : ℕ}
open CollatzLocal.Batch CollatzLocal.Narrow.Pack NewPack

variable {p f : ℕ → ℕ}

theorem tabla (hn : 6 ≤ n) (hk : n ≤ 2 ^ k) (hr : 2 ≤ r)
    (htip : 134217727 ≤ 61 * digit (clean n (p 1)) 0)
    (hall : ∀ h < r, check n r k 4 p h = true) : Table (value n r p) := by
  have hn' : 0 < n := by omega
  have hr' : 0 < r := by omega
  have hp : Repeats (r*n) (value n r p) := value_mod n r p
  refine ⟨value_le hn' r p,?_,?_⟩
  · rw [value,Nat.mod_eq_of_lt (by omega : 1 < r),
      Nat.div_eq_of_lt (by omega : 1 < r),Nat.zero_mod]
    exact htip
  have small (i : ℕ) (hi : i < r*n) : good (value n r p) i := by
    have hh := Nat.mod_lt i hr'
    have hj : i / r < n := (Nat.div_lt_iff_lt_mul hr').mpr (by rwa [mul_comm])
    have hw := good_row hn hr hk hh (hall _ hh) hj
    rwa [Nat.mod_add_div] at hw
  intro h
  have hs := small _ (Nat.mod_lt h (Nat.mul_pos hr' hn'))
  rw [good,hp.affine 3 0,hp.affine 3 2,hp.affine 3 1,hp.affine 12 6,
    hp.layered 4 false,hp.layered 4 true] at hs
  exact hs

theorem pico (hp : Repeats n f) (s : Bool) (k : ℕ) : Repeats n (peak f k s) := by
  induction k with
  | zero => exact hp.layered 0 s
  | succ k ih =>
    intro i
    rw [peak,ih i,hp.layered (k+1) s,peak]

theorem par (hp : Repeats n f) (h : i ≡ j [MOD n]) : f i = f j := by
  rw [←hp i,←hp j,h]

theorem periodo (hp : Repeats n f) (h : i ≡ j [MOD 3*n]) :
    lifted f i = lifted f j := by
  have h3 : i%3 = j%3 := h.of_mul_right n
  have he : i/3 ≡ j/3 [MOD n] := by
    apply Nat.ModEq.mul_left_cancel' (by decide : 3≠(0:ℕ))
    apply Nat.ModEq.add_left_cancel' (i%3)
    rw [Nat.mod_add_div,h3,Nat.mod_add_div]
    exact h
  rw [lifted,lifted,h3,par (pico hp false 3) he,par (pico hp true 3) he,
    par (pico hp false 3) ((he.mul_left 4).add_right 2)]

theorem todas (hc : Table f) (hp : Repeats (3^n) f) : Etiquetas (lifted f) := by
  have ht := hc.tip.trans (Nat.mul_le_mul_left 61 (hc.below 1))
  refine uniforme (n:=n+1) ⟨by omega,fun i => (hc.top i).trans ht,hc.expand⟩
    (fun i => (hc.top i).trans (by decide)) fun i j h => ?_
  rw [pow_succ'] at h
  exact periodo hp h

theorem pesas (htip : 134217727 ≤ 61 * digit (clean 6561 (p 1)) 0)
    (hall : ∀ h < 6561, check 6561 6561 13 4 p h = true) : ∃ v, Etiquetas v :=
  ⟨_, todas (n:=16) (tabla (by decide) (by decide) (by decide) htip hall)
    (value_mod 6561 6561 p)⟩

#print axioms tabla
#print axioms pesas
end
end Ratón.Tronco
