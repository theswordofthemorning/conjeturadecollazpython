import BandaParejas
import CostoInicial

/-!
  Para aplicar el coste de una banda a una lista comprimida importa que
  desaparezca la diferencia inicial. Se trunca el nivel por arriba con
  localiza y se paga la deriva en un empate mediante el segundo fondo.
-/
namespace Listas
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open scoped Classical
noncomputable section
variable {p q r : Pt} {x t : ℝ} {k n : ℕ}
variable {A : SetP} {N j : ℕ} {a : ℝ}

def parcialPar (i : ℕ) (x : ℝ) (p q : Pt) :=
  (Parejas.tasa i:ℝ) *
    (fondo 0.994 0.996 x p q + if i=0 then 0 else (gap p q:ℝ)) -
  (Parejas.restante i p q:ℝ)

theorem tramo_pos (i : ℕ) (x : ℝ) (p q : Pt) :
    0 ≤ parcialPar i x p q := by
  have ha := fondo_pos segunda x p q
  by_cases he : i=0
  · simp [parcialPar,Parejas.restante,Parejas.tasa,he,ha]
  rw [parcialPar,ite_eq_right he,sub_nonneg]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha)
    (Nat.cast_nonneg (Parejas.tasa i)))
  exact_mod_cast Parejas.cabe i p q

theorem baja_par (i : ℕ) (hp : 0 ≤ v x p) (hq : 0 ≤ v x q) (he : p ≠ q) :
    parcialPar i (root x 0) (adv 0 p) (adv 0 q) +
    parcialPar i (root x 1) (adv 1 p) (adv 1 q) +
    2 * (Parejas.marca i p q:ℝ) ≤ 2 * parcialPar i x p q := by
  have hb := fondo_baja segunda hp hq he
  by_cases hi : i=0
  · subst i
    have hh : (Parejas.marca 0 p q:ℝ) ≤ pago 0.994 x p q := by
      unfold Parejas.marca
      split
      · rename_i h
        simpa using pago_uno h.2 0.994 x
      simpa using pago_pos (by norm_num : (0:ℝ)≤0.994) x p q
    simp only [parcialPar,Parejas.tasa,Parejas.restante,ite_true,Nat.cast_one,
      Nat.cast_zero,one_mul,add_zero,sub_zero]
    linarith only [hb,hh]
  have h : 2*((Parejas.localiza i p q:ℝ)+Parejas.marca i p q) ≤
      (Parejas.localiza i (adv 0 p) (adv 0 q):ℝ) +
       Parejas.localiza i (adv 1 p) (adv 1 q) := by
    exact_mod_cast Parejas.paso (Nat.pos_of_ne_zero hi) p q
  have hh := Nat.cast_nonneg (α:=ℝ) (Parejas.tasa i)
  simp only [parcialPar,Parejas.restante,ite_eq_right hi]
  linarith only [h,mul_le_mul_of_nonneg_left hb hh,mul_le_mul_of_nonneg_left
    (desvio x p q) hh]

theorem sobre_par (i j : ℕ) (hp : 0 ≤ v x p) (hq : 0 ≤ v x q) :
    ∑ k ∈ range j, Parejas.peso i k p q ≤ parcialPar i x p q := by
  induction j generalizing x p q with
  | zero => simpa using tramo_pos i x p q
  | succ j ih =>
    by_cases he : p=q
    · subst q
      simpa [Parejas.peso,Parejas.marca] using tramo_pos i x p p
    linarith only [Parejas.doble i j p q,baja_par i hp hq he,
      ih (adv_nn hp 0) (adv_nn hq 0),ih (adv_nn hp 1) (adv_nn hq 1)]

theorem tope_par (i : ℕ) (x : ℝ) (p q : Pt) :
    parcialPar i x p q ≤
      (Parejas.tasa i:ℝ)*(centro+8100+size x p q+i) := by
  have hb := pow_le_one₀ (by norm_num : (0:ℝ)≤0.994)
    (by norm_num : (0.994:ℝ)≤1) (n:=gap p q)
  have hf : fondo 0.994 0.996 x p q ≤ centro+8100+size x p q := by
    have h := mul_le_of_le_one_left
      (add_nonneg zero_le_one (mul_nonneg (by norm_num : (0:ℝ)≤0.01) (size_nonneg x p q))) hb
    have hu := tope_fondo segunda x p q
    unfold pago at hu
    linarith only [h,hu]
  have hm := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) (Parejas.tasa i))
  by_cases hi : i=0
  · simpa [parcialPar,Parejas.restante,hi] using hm
  have h : (Parejas.tasa i:ℝ)*((gap p q:ℝ)-i) ≤ (Parejas.restante i p q:ℝ) := by
    have hl : (gap p q:ℝ)-i ≤ ↑(gap p q-i) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : gap p q ≤ (gap p q-i)+i)
    refine le_trans (mul_le_mul_of_nonneg_left hl
      (Nat.cast_nonneg (Parejas.tasa i))) ?_
    simp only [Parejas.restante,Parejas.tasa,ite_eq_right hi]
    exact_mod_cast Parejas.recta i p q
  rw [parcialPar,ite_eq_right hi]
  linarith only [h,hm]

end
#print axioms tramo_pos
#print axioms baja_par
#print axioms sobre_par
#print axioms tope_par
end Listas
