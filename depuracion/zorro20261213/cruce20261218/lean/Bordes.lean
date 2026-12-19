import Altura

/-! Contar los tres primeros intervalos diádicos con su restricción de altura.
    Se paga con una cota común únicamente la cola que queda fuera del cálculo. -/
namespace Capas
open Finset CollatzLocal.Descent CollatzLocal.Descent.Record
open CollatzLocal.Rival CollatzLocal.Slide
open Tramos

variable {S : Finset ℕ} {b n : ℕ}

theorem doble (n b : ℕ) :
    (Affine.live (b+16) n).card ≤ 2 * (Affine.live b n).card := by
  have hh := Affine.twice n b
  rw [Affine.step] at hh
  omega

theorem cuenta_alta (hb : b ≤ 112) (n : ℕ) :
    ((Affine.live b n).card : ℝ) ≤ 78 * ((ballot 27 43 n).card : ℝ) := by
  have h : (Affine.live b n).card ≤ 4 * (Affine.live 80 n).card := by
    have ha := Affine.mono hb n
    have h1 := doble n 80
    have h2 := doble n 96
    change (Affine.live 96 n).card ≤ 2 * (Affine.live 80 n).card at h1
    change (Affine.live 112 n).card ≤ 2 * (Affine.live 96 n).card at h2
    omega
  have he : ((Affine.live b n).card : ℝ) ≤ 4 * ((Affine.live 80 n).card : ℝ) := by
    exact_mod_cast h
  linarith only [he,Affine.count n]

theorem cola (hb : b ≤ 112)
    (h : ∀ y ∈ S, 2^(n+4) ≤ y ∧ y%3 ≠ 0 ∧ ∀ m, Affine.Clear b m y) :
    harm S ≤ 78 * (0.494 * price 27 43 n) := by
  let r y := Nat.log 2 y - 4
  let u := S.sup r + 1
  have g (y : ℕ) (hy : y ∈ S) : r y ∈ Ico n u := by
    have ht := Nat.le_log_of_pow_le (by decide) (h _ hy).1
    exact mem_Ico.mpr ⟨by unfold r; omega, Nat.lt_succ_of_le (le_sup hy)⟩
  rw [harm_groups _ g]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ballot_sum (p:=27) (q:=43) (by decide) n u) (by norm_num : 0 ≤ (0.494 : ℝ)))
      (by norm_num : 0 ≤ (78 : ℝ)))
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun m _ => ?_
  have estructura (y : ℕ) (hy : y ∈ S.filter (fun y => r y = m)) :
      0 < y ∧ Nat.log 2 y = m+4 ∧ y%3 ≠ 0 ∧ Affine.Clear b m y := by
    obtain ⟨hm,hr⟩ := mem_filter.mp hy
    obtain ⟨hp,hd,ht⟩ := h y hm
    have := Nat.le_log_of_pow_le (by decide) hp
    unfold r at hr
    exact ⟨lt_of_lt_of_le (by positivity) hp, by omega, hd, ht _⟩
  refine (octava estructura).trans ?_
  unfold prob
  have hc := div_le_div_of_nonneg_right (cuenta_alta hb m) (by positivity : (0:ℝ) ≤ 2^m)
  rw [mul_div_assoc] at hc
  linarith only [hc]

def Condicion (b n y : ℕ) : Prop :=
  2^(n+4) ≤ y ∧ y%3 ≠ 0 ∧ (∀ m, Affine.Clear b m y) ∧
  ∀ L, y < 2^(n+4+L) → ∀ m, Affine.Clear (min b (27*L-2)) m y

theorem condicion {z y : ℕ} (hn : 16 ≤ n+4) (hz : 2^(n+4) ≤ z)
    (hs : Steep 27 43 z) (h : y ∈ previos b z) : Condicion b n y := by
  obtain ⟨hy,hu,j,hj,he,hc⟩ := testigo h
  refine ⟨hz.trans hy,hu,futuro hj he hc hs,fun L hl =>
    limite hs ((Nat.pow_le_pow_right (by decide) hn).trans hz) h ?_⟩
  rw [pow_add, mul_comm] at hl
  exact hl.trans_le (Nat.mul_le_mul_left _ hz)

noncomputable def tramo (b n k : ℕ) :=
  parte (min b 25) n 1 + parte (min b 52) (n+1) 1 +
  parte (min b 79) (n+2) 1 + parte b (n+3) k

private theorem primero (i : ℕ) (h : ∀ y ∈ S, Condicion b n y)
    (hi : ∀ y ∈ S, 2^(n+i+4) ≤ y) :
    harm S ≤ 0.494 * parte (min b (27*(i+1)-2)) (n+i) 1 +
      harm (S.filter fun y => ¬ y < 2^(n+(i+1)+4)) := by
  rw [harm_parts S (fun y => y < 2^(n+(i+1)+4))]
  refine add_le_add (intervalo ?_) le_rfl
  intro y hy
  obtain ⟨hm,hl⟩ := mem_filter.mp hy
  refine ⟨hi _ hm,hl,(h _ hm).2.1,(h _ hm).2.2.2 (i+1) ?_⟩
  rwa [show n+4+(i+1) = n+(i+1)+4 by omega]

theorem inicial (k : ℕ) (hb : b ≤ 112) (h : ∀ y ∈ S, Condicion b n y) :
    harm S ≤ 0.494 * tramo b n k + 78 * (0.494 * price 27 43 (n+3+k)) := by
  let A := S.filter fun y => ¬ y < 2^(n+1+4)
  let B := A.filter fun y => ¬ y < 2^(n+2+4)
  let C := B.filter fun y => ¬ y < 2^(n+3+4)
  have ha (y) (hy : y ∈ A) := h y (mem_filter.mp hy).1
  have hb' (y) (hy : y ∈ B) := ha y (mem_filter.mp hy).1
  have hc (y) (hy : y ∈ C) := hb' y (mem_filter.mp hy).1
  have p0 := primero 0 h (fun y hy => (h y hy).1)
  have p1 := primero 1 ha (fun _ hy => le_of_not_gt (mem_filter.mp hy).2)
  have p2 := primero 2 hb' (fun _ hy => le_of_not_gt (mem_filter.mp hy).2)
  have p3 : harm C ≤ 0.494 * parte b (n+3) k + 78 * (0.494 * price 27 43 (n+3+k)) := by
    rw [harm_parts C (fun y => y < 2^(n+3+k+4))]
    refine add_le_add (intervalo (b:=b) ?_) (cola hb ?_)
    · intro y hy
      obtain ⟨hm,hl⟩ := mem_filter.mp hy
      exact ⟨le_of_not_gt (mem_filter.mp hm).2,hl,(hc y hm).2.1,(hc y hm).2.2.1⟩
    · intro y hy
      obtain ⟨hm,hl⟩ := mem_filter.mp hy
      exact ⟨le_of_not_gt hl,(hc y hm).2.1,(hc y hm).2.2.1⟩
  unfold tramo
  change harm S ≤ 0.494 * parte (min b 25) n 1 + harm A at p0
  change harm A ≤ 0.494 * parte (min b 52) (n+1) 1 + harm B at p1
  change harm B ≤ 0.494 * parte (min b 79) (n+2) 1 + harm C at p2
  linarith only [p0,p1,p2,p3]

theorem suma (k : ℕ) (hb : b ≤ 112) (hn : 16 ≤ n+4)
    (h : ∀ z ∈ S, 2^(n+4) ≤ z ∧ z%3 ≠ 0 ∧ Steep 27 43 z) :
    ∑ z ∈ S, harm (previos b z) ≤
      0.494 * tramo b n k + 78 * (0.494 * price 27 43 (n+3+k)) := by
  classical
  have hd : Set.PairwiseDisjoint (S : Set ℕ) (previos b) := by
    intro z hz w hw hn
    exact disjoint_left.mpr fun _ hy hy' => hn (unico hy (h _ hz).2.2 hy' (h _ hw).2.2)
  have he : harm (S.biUnion (previos b)) = ∑ z ∈ S, harm (previos b z) := sum_biUnion hd
  rw [← he]
  refine inicial k hb ?_
  intro y hy
  obtain ⟨z,hz,hy⟩ := mem_biUnion.mp hy
  exact condicion hn (h z hz).1 (h z hz).2.2 hy

#print axioms cuenta_alta
#print axioms cola
#print axioms condicion
#print axioms inicial
#print axioms suma
end Capas
