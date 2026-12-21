import Precision
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
  Se cobra una vez cada primera caída, por fecha. Se conserva el mismo
  reloj final para todas las entradas aunque salgan después del intervalo.
-/
namespace Regresos
open Salidas Reinicios Finset
open scoped Classical

variable {j l h x a k t : ℕ} {d : ℕ → ℕ}

def imagen (h k : ℕ) : Finset ℕ := (range (2^h)).image (iterar k)

def Cruza (d : ℕ → ℕ) (x j : ℕ) : Prop := 3^peso j x * 2^(d j) ≤ 2^j

noncomputable def pendientes (h : ℕ) (d : ℕ → ℕ) :=
  (range (2^h)).filter (fun x => ∀ j≤h, ¬Cruza d x j)

noncomputable def fechas (h : ℕ) (d : ℕ → ℕ) :=
  (range (h+1)).filter (fun j => ∃ x, x<2^h ∧ Cruza d x j ∧ ∀ i<j, ¬Cruza d x i)

theorem ancho (g : Cruza d x j) : d j≤j := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
  have hi := Nat.mul_le_mul_right (2^d j) (show 1≤3^peso j x from Nat.pow_pos (by decide))
  rw [one_mul] at hi
  exact hi.trans g

theorem cae (hx : x<2^h) (hj : j≤h) (g : Cruza d x j) :
    iterar j x < 2^(h-d j) := by
  have ha := ancho g
  have p : x < 2^j * 2^(h-j) := by rw [←pow_add,Nat.add_sub_of_le hj]; exact hx
  refine Nat.lt_of_mul_lt_mul_right (show iterar j x*2^d j < 2^(h-d j)*2^d j from ?_)
  calc
    _ < (3^peso j x*2^(h-j))*2^d j :=
      Nat.mul_lt_mul_of_pos_right (Precision.porDebajo _ _ _ p) (Nat.pow_pos (by decide))
    _ = (3^peso j x*2^d j)*2^(h-j) := by ring
    _ ≤ 2^j*2^(h-j) := Nat.mul_le_mul_right _ g
    _ = 2^(h-d j)*2^d j := by
      rw [←pow_add,←pow_add,Nat.add_sub_of_le hj,Nat.sub_add_cancel (by omega)]

theorem cubrir (hk : h≤k) (d : ℕ → ℕ) :
    imagen h k ⊆ (pendientes h d).image (iterar k) ∪
      (fechas h d).biUnion (fun j => imagen (h-d j) (k-j)) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  by_cases g : ∃ j, j≤h ∧ Cruza d x j
  · let j := Nat.find g
    obtain ⟨hj,hc⟩ : j≤h ∧ Cruza d x j := Nat.find_spec g
    have hp (i : ℕ) (hi : i<j) : ¬Cruza d x i :=
      fun he => Nat.find_min g hi ⟨by omega,he⟩
    refine mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨j,?_,?_⟩))
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),x,mem_range.mp hx,hc,hp⟩
    · apply mem_image.mpr
      refine ⟨iterar j x,mem_range.mpr (cae (mem_range.mp hx) hj hc),?_⟩
      rw [←sumar,Nat.add_sub_of_le (by omega)]
  · exact mem_union.mpr (Or.inl (mem_image.mpr
        ⟨x,mem_filter.mpr ⟨hx,fun j hj hg => g ⟨j,hj,hg⟩⟩,rfl⟩))

theorem pagar (hk : h≤k) (d : ℕ → ℕ) :
    (imagen h k).card ≤ (pendientes h d).card+
      ∑ j∈fechas h d, (imagen (h-d j) (k-j)).card := by
  apply (card_le_card (cubrir hk d)).trans
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_biUnion_le)

theorem fuente (g : j∈fechas h d) : d j≤j ∧ j≤h := by
  obtain ⟨p,_,_,q,_⟩ := mem_filter.mp g
  exact ⟨ancho q,Nat.le_of_lt_succ (mem_range.mp p)⟩

/-- d h j es el ahorro en bits que se exige desde h a fecha j.
    K fija los plazos y C garantiza el número de imágenes. -/
theorem tabla (D : ℕ → ℕ → ℕ) (K C : ℕ → ℕ) (H : ℕ)
    (hd : ∀ h≤H, ∀ j∈fechas h (D h), 0<D h j)
    (hk : ∀ h≤H, h≤K h)
    (ht : ∀ h≤H, ∀ j∈fechas h (D h), K (h-D h j)+j≤K h)
    (hc : ∀ h≤H, 2^h≤C h ∨
      (pendientes h (D h)).card + ∑ j∈fechas h (D h), C (h-D h j) ≤ C h)
    (h : ℕ) (hh : h≤H) (k : ℕ) (g : K h≤k) : (imagen h k).card ≤ C h := by
  induction h using Nat.strong_induction_on generalizing k with
  | h h ih =>
    rcases hc h hh with m|m
    · exact card_image_le.trans (by rw [card_range];exact m)
    apply (pagar ((hk h hh).trans g) (D h)).trans
    apply le_trans _ m
    apply Nat.add_le_add_left
    apply sum_le_sum
    intro j hj
    have ha := hd h hh j hj
    have hb := ht h hh j hj
    have hp := fuente hj
    apply ih _ (by omega) (by omega) _ (by omega)

#print axioms cae
#print axioms pagar
#print axioms tabla
end Regresos
