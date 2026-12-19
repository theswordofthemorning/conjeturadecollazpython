import Cubica

/-!
  Tras fijar los primeros dígitos comunes, una progresión con paso impar
  permuta los sufijos completos. Se usan exactamente las mismas letras
  en los dos miembros de cada pareja.
-/
namespace Parejas
open Fuse Fuse.Linear Fuse.Couple Finset Auditoria TresPistas
open scoped Classical
variable {p q : Pt} {g : ℕ → ℕ → ℝ} {c w : ℕ}

theorem concatena (j k x : ℕ) (p : Pt) :
    walk (j+k) x p = walk k (x/2^j) (walk j x p) := by
  induction j generalizing x p with
  | zero => simp [walk]
  | succ j ih =>
    rw [Nat.succ_add,walk,walk,ih,Nat.div_div_eq_div_mul,←pow_succ']

theorem durante (p q : Pt) (k x : ℕ) :
    gap p q ≤ gap (walk k x p) (walk k x q) + k := by
  induction k generalizing p q x with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk,walk]
    have := ih (adv (x%2) p) (adv (x%2) q) (x/2)
    have := gap_step p q (x%2)
    omega

theorem permuta (hw : Odd w) (k c : ℕ) :
    ((range (2^k)).image (fun x => (c+w*x)%2^k) = range (2^k)) ∧
      Set.InjOn (fun x => (c+w*x)%2^k) ↑(range (2^k) : Finset ℕ) := by
  have hi : Set.InjOn (fun x => (c+w*x)%2^k) ↑(range (2^k) : Finset ℕ) := by
    intro a ha b hb e
    have he : c+w*a ≡ c+w*b [MOD 2^k] := e
    have hu : (2^k).Coprime w := (Nat.coprime_two_right.mpr hw).symm.pow_left k
    exact (Nat.ModEq.cancel_left_of_coprime hu (he.add_left_cancel' c)).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  refine ⟨eq_of_subset_of_card_le ?_ (card_image_of_injOn hi).symm.le,hi⟩
  intro y hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp hy
  exact mem_range.mpr (Nat.mod_lt _ (by positivity))

def gira (g : ℕ → ℕ → ℝ) (w c k i : ℕ) := g k (c+w*i)

theorem gira_periodo (h : ∀ k n j, g k (2^k*n+j)=g k j) (w c k n j : ℕ) :
    gira g w c k (2^k*n+j)=gira g w c k j := by
  unfold gira
  rw [show c+w*(2^k*n+j)=2^k*(w*n)+(c+w*j) by ring,h]

theorem gira_media (h : ∀ k n j, g k (2^k*n+j)=g k j) (hw : Odd w) (c : ℕ) :
    media (gira g w c) = media g := by
  funext k
  obtain ⟨ha,hb⟩ := permuta hw k c
  have e (x : ℕ) : g k (x%2^k) = g k x := by
    rw [←h k (x/2^k),add_comm,Nat.mod_add_div]
  unfold media gira
  have hs := sum_image (f:=g k) hb
  simp only [ha,e] at hs
  rw [hs]

theorem indice_impar (hw : Odd w) (c i : ℕ) (p q : Pt) :
    Summable (costeQ (fun x =>
      estrechas i p q (Nat.log 2 x) (c+w*x))) := by
  let g := fun k r => (marca i (walk k r p) (walk k r q):ℝ)
  have hs : Summable (media g) := by
    have hp : 0 ≤ v 0 p := by simp [v]
    have hq : 0 ≤ v 0 q := by simp [v]
    exact summable_of_sum_range_le (fun j =>
      div_nonneg (sum_nonneg fun r _ => Nat.cast_nonneg _) (by positivity))
      (fun n => ocupacion i n hp hq)
  have per : ∀ k n j, g k (2^k*n+j)=g k j := by
    intro k n j
    simp only [g,periodo]
  have ht := transferencia (B:=fun k x => estrechas i p q k (c+w*x))
    (gira_periodo per w c) (fun _ _ => Nat.cast_nonneg _) (by
      rintro k j ⟨hne,hg⟩
      unfold juntas at hne
      simp [g,gira,marca,hne,hg]) ((gira_media per hw c).symm ▸ hs) (by decide : 0<1)
  simpa only [plazo,Nat.div_one] using ht

theorem banda_impar (hw : Odd w) (c B : ℕ) (p q : Pt) :
    Summable (costeQ (fun x => let k := Nat.log 2 x
      ¬juntas k (c+w*x) p q ∧ gap (walk k (c+w*x) p) (walk k (c+w*x) q) ≤ B)) := by
  refine suma_subconjunto ?_ (finita (range (B+1)) (fun i => indice_impar hw c i p q))
  exact fun _ h => ⟨_,mem_range.mpr (Nat.lt_succ_of_le h.2),h.1,rfl⟩

#print axioms concatena
#print axioms durante
#print axioms permuta
#print axioms gira_periodo
#print axioms gira_media
#print axioms indice_impar
#print axioms banda_impar
end Parejas
