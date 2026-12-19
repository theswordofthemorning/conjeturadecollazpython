import Rareza

/-!
  Cota exponencial efectiva para una sola rama en un período binario.
  Cada extremo vale por separado, con la misma cota. Ninguna hipótesis
  sobre cómo se eligió la segunda rama.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}

def Centrada (d : ℕ) (f : ℕ → ℝ) :=
  Local d f ∧ mediaB d f=0 ∧ ∀ i, |f i|≤1

def cola (d : ℕ) (f : ℕ → ℝ) (ε : ℝ) (k x : ℕ) :=
  ((k/d:ℕ):ℝ)*ε ≤ lotes d f (k/d) x

theorem Centrada.neg (h : Centrada d f) : Centrada d (fun x => -f x) := by
  refine ⟨fun n r => congrArg Neg.neg (h.1 n r),?_,fun x => by simpa using h.2.2 x⟩
  simp only [mediaB,sum_neg_distrib,neg_div]
  exact neg_eq_zero.mpr h.2.1

theorem negativos (f : ℕ → ℝ) (d n x : ℕ) :
    lotes d (fun y => -f y) n x = -lotes d f n x := by
  induction n generalizing x with
  | zero => simp [lotes]
  | succ n ih => rw [lotes,lotes,ih,neg_add]

theorem Centrada.periodo (h : Centrada d f) (ε : ℝ) (k : ℕ) :
    Local k (marca (cola d f ε k)) := by
  intro i x
  have e : cola d f ε k (2^k*i+x) ↔ cola d f ε k x := by
    unfold cola
    rw [(h.1.lotes (k/d)).alarga (Nat.mul_div_le k d) i x]
  exact if_congr e rfl rfl

theorem Centrada.pagar (h : Centrada d f) (he : 0<ε) (he' : ε≤2) (k : ℕ) :
    mediaB k (marca (cola d f ε k)) ≤ Real.exp (-(ε^2)/4)^(k/d) := by
  let u := ε/2
  have ht : |u|≤1 := by unfold u; rw [abs_of_pos (by positivity)]; linarith
  have ht' : u^2-u*ε=-(ε^2)/4 := by unfold u; ring
  apply le_trans (cobrar (f:=peaje d (k/d) f u ε)
    (fun x => by unfold peaje inclina; positivity) (fun x hx => peaje_uno hx
      (show 0≤u by unfold u; positivity)) k)
  rw [(peaje_local h.1 (k/d) u ε).sube (Nat.mul_div_le k d)]
  exact (peaje_cota h.1 h.2.1 h.2.2 ht ε (k/d)).trans_eq (by rw [ht'])

theorem Centrada.suma (h : Centrada d f) (hd : 0<d) (he : 0<ε) (he' : ε≤2) :
    rara (cola d f ε) := by
  refine ⟨h.periodo ε,?_⟩
  have hs := summable_geometric_of_lt_one (Real.exp_pos (-(ε^2)/4)).le
    (Real.exp_lt_one_iff.mpr (by have := sq_pos_of_pos he; linarith))
  exact Summable.of_nonneg_of_le (fun k => by rw [proporcion]; positivity)
    (h.pagar he he') (divide_serie (fun i => by positivity) hs hd 0)

def normal (d : ℕ) (f : ℕ → ℝ) (ε : ℝ) (k x : ℕ) :=
  |lotes d f (k/d) x| < ((k/d:ℕ):ℝ)*ε

theorem Centrada.normalidad (h : Centrada d f) (hd : 0<d) (he : 0<ε) (he' : ε≤2)
    (hw : Odd w) (c i : ℕ) (hm : 0<m) :
    Summable (costeQ (fun x =>
      let k := plazo m x
      ¬ normal d f ε (k-i) (iterar (min k i) (c+w*x)))) := by
  refine suma_subconjunto ?_ (serie_union
    (((h.suma hd he he').corre i).serie hw c hm)
    (((h.neg.suma hd he he').corre i).serie hw c hm))
  intro x hx
  simp only [cola,negativos]
  simp only [normal,abs_lt,not_and_or,not_lt] at hx
  rcases hx with h0|h0
  · exact Or.inr (by linarith only [h0])
  exact Or.inl h0

#print axioms Centrada.neg
#print axioms negativos
#print axioms Centrada.periodo
#print axioms Centrada.pagar
#print axioms Centrada.suma
#print axioms Centrada.normalidad
end
end Baile
