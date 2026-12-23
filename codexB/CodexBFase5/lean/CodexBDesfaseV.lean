import CodexBEtiquetasV
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Codex B · Coste armónico de los techos donde la salida física
   carece de récord de precio. La fecha y el origen son los mismos. -/
namespace CodexBDesfaseV
open Salidas Reinicios CodexBRecordPrecio Finset Real
variable {x i j n b h k : ℕ}

def SaleEn (x b j : ℕ) := b< iterar j x ∧ ∀ i<j, iterar i x≤b

def Desfase (x b : ℕ) := x≤b ∧ ∃ j, SaleEn x b j ∧ ¬Record x j

open Classical in
noncomputable def multa (x b : ℕ) : ℝ :=
  if Desfase x b then 1/((b:ℝ)+1) else 0

noncomputable def costo (x h : ℕ) : ℝ :=
  ∑ b∈range h, multa x b

def techo (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => max (techo x n) (iterar (n+1) x)

theorem unica (p : SaleEn x b i) (u : SaleEn x b j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (p.1.not_ge (u.2 _ h))
  · exact h
  exact False.elim (u.1.not_ge (p.2 _ h))

theorem domina (x n i : ℕ) (l : i≤n) : iterar i x≤techo x n := by
  induction n with
  | zero => rw [show i=0 by omega];exact le_rfl
  | succ n ih =>
    rw [techo]
    rcases Nat.eq_or_lt_of_le l with rfl|h
    · exact le_max_right _ _
    exact (ih (by omega)).trans (le_max_left _ _)

theorem positivo (p : 0<x) (n : ℕ) : 0<techo x n :=
  p.trans_le (domina x n 0 (Nat.zero_le _))

theorem no_neg (x b : ℕ) : 0≤multa x b := by unfold multa;split <;> positivity

theorem mono (x : ℕ) (q : h≤k) : costo x h≤costo x k :=
  sum_le_sum_of_subset_of_nonneg (range_mono q) (fun _ _ _=>no_neg _ _)

theorem cero (x : ℕ) : costo x x=0 := by
  apply sum_eq_zero
  intro b u
  have v := mem_range.mp u
  have w : ¬Desfase x b := fun t=>v.not_ge t.1
  simp [multa,w]

theorem log_paso (h : 0<b) :
    (1:ℝ)/(b+1) ≤ log ((b:ℝ)+1) - log b := by
  have p : 0<(b:ℝ) := by positivity
  have u := Real.log_le_sub_one_of_pos (by positivity : 0<(b:ℝ)/(b+1))
  rw [Real.log_div (by positivity) (by positivity)] at u
  have g : (b:ℝ)/(b+1)-1= -(1/(b+1)) := by field_simp;ring
  linarith only [u,g]

theorem intervalo (x : ℕ) (a : 0<h) (l : h≤k) :
    costo x k-costo x h≤ log k-log h := by
  induction k, l using Nat.le_induction with
  | base => simp
  | succ b t ih =>
    have g : multa x b≤1/(b+1:ℝ) := by unfold multa;split <;> first | exact le_rfl | positivity
    have f := g.trans (log_paso (a.trans_le t))
    rw [costo,sum_range_succ,Nat.cast_succ]
    unfold costo at *
    linarith only [ih,f]

theorem gratis (g : Record x (n+1)) :
    costo x (techo x (n+1))=costo x (techo x n) := by
  have d (b : ℕ) (m : b<techo x (n+1)) (l : techo x n≤b) : ¬Desfase x b := by
    rintro ⟨_,j,h,f⟩
    rw [techo] at m
    have q : SaleEn x b (n+1) :=
      ⟨by omega,fun i e=>(domina x n i (by omega)).trans l⟩
    exact f ((unica q h) ▸ g)
  have u : techo x n≤techo x (n+1) := by rw [techo];exact le_max_left _ _
  symm
  apply sum_subset (range_mono u)
  intro b l v
  have := d b (mem_range.mp l) (by simp only [mem_range] at v;omega)
  simp [multa,this]

end CodexBDesfaseV

#print axioms CodexBDesfaseV.unica
#print axioms CodexBDesfaseV.intervalo
#print axioms CodexBDesfaseV.gratis
