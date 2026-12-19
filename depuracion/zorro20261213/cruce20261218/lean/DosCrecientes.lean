import SerieAbanico

/-!
  Transferencia a enteros con una lista que depende de la longitud,
  sin necesidad de fijar primero una lista arbitraria e inmóvil.
-/
namespace Listas
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open scoped Classical
noncomputable section
variable {p q r : Pt} {x t : ℝ} {k n : ℕ}
variable {A : SetP} {N j : ℕ} {a : ℝ}
open Auditoria

theorem por_bandas {L : ℕ → ℕ} {f g : ℕ → ℝ} {m : ℕ}
    (hm : ∀ n, L n ≤ L (n+1)) (hb : ∀ n, n ≤ L n)
    (hf : ∀ x, 0≤f x) (hg : ∀ h, 0≤g h) (hs : Summable g)
    (he : ∀ h, m ≤ h → ∑ i ∈ Ico (L h) (L (h+1)), f i ≤ g h) :
    Summable f := by
  have h (n : ℕ) : ∑ i ∈ range (L (m+n)), f i ≤
      (∑ i ∈ range (L m), f i)+∑ i ∈ range n, g (m+i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [←Nat.add_assoc,←sum_range_add_sum_Ico _ (hm _),sum_range_succ,←add_assoc]
      exact add_le_add ih (he _ (by omega))
  have hu : Summable (fun i => g (m+i)) :=
    hs.comp_injective (i:=fun i => m+i) (fun _ _ e => Nat.add_left_cancel e)
  apply summable_of_sum_range_le (c := (∑ i ∈ range (L m), f i)+∑' i, g (m+i)) hf
  intro n
  have hn : n ≤ L (m+n) := (Nat.le_add_left ..).trans (hb _)
  refine (sum_le_sum_of_subset_of_nonneg (range_mono hn) fun _ _ _ => hf _).trans
    ((h n).trans ?_)
  exact add_le_add le_rfl (hu.sum_le_tsum _ (fun _ _ => hg _))

theorem lado_crece (h : ℕ) : lado h ≤ lado (h+1) :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem lado_largo (h : ℕ) : h ≤ lado h :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem serie_listas : Summable (fun k => mu 2 (formas k) k) := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num)).mul_left lote
  exact por_bandas lado_crece lado_largo (fun _ => mu_pos ..)
    (fun _ => mul_nonneg lote_pos.le (by positivity)) hs (m:=20) (fun _ h => por_banda h)

def Dos (m x : ℕ) := dos (formas (plazo m x)) (plazo m x) x

theorem creciente {m : ℕ} (hm : 0<m) : Summable (costeQ (fun x => ¬Dos m x)) := by
  refine transferencia (B:=fun k u => ¬dos (formas k) k u) (g:=fun k => indica 2 (formas k) k)
    ?_ ?_ ?_ serie_listas hm
  · intro k n j
    unfold indica
    rw [show walk k (2^k*n+j)=walk k j by exact funext (periodo k j n)]
  · intro k y
    unfold indica
    split <;> norm_num
  · intro k y h
    unfold dos at h
    rw [indica,ite_eq_right h]

theorem restricta {m : ℕ} (hm : 0<m) (s : ℕ → SetP)
    (hs : ∀ x, s x ⊆ formas (plazo m x)) :
    Summable (costeQ (fun x => ¬ dos (s x) (plazo m x) x)) := by
  refine suma_subconjunto ?_ (creciente hm)
  exact fun _ h hu => h ((card_le_card (image_mono _ (hs _))).trans hu)

end
#print axioms por_bandas
#print axioms serie_listas
#print axioms creciente
#print axioms restricta
end Listas
