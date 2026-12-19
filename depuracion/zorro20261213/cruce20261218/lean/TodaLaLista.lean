import DosCrecientes

/-!
  Para el último par basta un árbol de comparaciones con una arista
  entre cada par de niveles sucesivos. En total los incrementos de
  nivel pagan sólo el intervalo recorrido.
-/
namespace Listas
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open scoped Classical
noncomputable section
variable {p q r : Pt} {x t : ℝ} {k n : ℕ}
variable {A : SetP} {N j : ℕ} {a : ℝ}
variable {m : ℕ}

def B : ℝ := 2^5200

theorem Bpos : 0<B := pow_pos (by norm_num) _

theorem inserta (hq : q ∈ A) (p : Pt) (k : ℕ) :
    mu 1 (insert p A) k ≤ mu 1 A k + survive k p q := by
  unfold mu media survive
  rw [←add_div,←sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro i _
  by_cases h : walk k i p=walk k i q
  · have he : walk k i p ∈ A.image (walk k i) := h.symm ▸ mem_image_of_mem _ hq
    rw [ite_eq_left h,add_zero,indica,image_insert,insert_eq_of_mem he]
    exact le_rfl
  rw [ite_eq_right h]
  unfold indica
  split <;> split <;> norm_num

theorem cadena (hm : 0<m) (hv : Valid A x) (ha : A.Nonempty) :
    ∃ p ∈ A, (∀ q ∈ A, q.1 ≤ p.1) ∧
    (m:ℝ)*mu 1 A (m^2) ≤ B*(A.card+p.1+2*mass A x-Real.sqrt (v x p)) := by
  induction A using Finset.strongInductionOn
  · rename_i A ih
    obtain ⟨p,hp,hu⟩ := exists_max_image A Prod.fst ha
    refine ⟨p,hp,hu,?_⟩
    by_cases he : (A.erase p).Nonempty
    · have hl : Valid (A.erase p) x :=
        fun a h => hv a (mem_of_mem_erase h)
      obtain ⟨q,hq,_,h⟩ := ih _ (erase_ssubset hp) hl he
      have hq' := mem_of_mem_erase hq
      have hg : (gap p q:ℝ)+q.1=p.1 := by
        have := hu q hq'
        exact_mod_cast (show gap p q+q.1=p.1 by unfold gap Nat.dist; omega)
      have hc : ((A.erase p).card:ℝ)+1 = A.card := by
        exact_mod_cast card_erase_add_one hp
      have hi : mass (A.erase p) x + Real.sqrt (v x p)=mass A x :=
        sum_erase_add _ _ hp
      have hh := inserta hq p (m^2)
      rw [insert_erase hp] at hh
      have ht := fair_tail hm (hv p hp) (hv q hq')
      change (m:ℝ)*survive _ _ _ ≤ B*_ at ht
      unfold size at ht
      refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) m)).trans ?_
      rw [mul_add]
      refine (add_le_add h ht).trans_eq ?_
      rw [←mul_add]
      congr 1
      linarith only [hi,hg,hc]
    have ha' := insert_erase hp
    rw [not_nonempty_iff_eq_empty.mp he] at ha'
    rw [←ha',show insert p (∅:SetP)={p} by simp]
    have hm' : mu 1 {p} (m^2)=0 := by simp [mu,media,indica]
    rw [hm',mul_zero]
    refine mul_nonneg Bpos.le ?_
    simp only [mass,sum_singleton]
    linarith only [Real.sqrt_nonneg (v x p),Nat.cast_nonneg (α:=ℝ) p.1,
      Nat.cast_nonneg (α:=ℝ) ({p} : SetP).card]

theorem suma_lineal (hm : 0<m) (hl : Altas N 0 A x) :
    (m:ℝ)*mu 1 A (m^2) ≤ B*((2^21+1)*N+3*mass A x) := by
  rcases A.eq_empty_or_nonempty with e|he
  · rw [e]
    have hc : mu 1 ∅ (m^2)=0 := by simp [mu,media,indica]
    rw [hc,mul_zero,mass,sum_empty]
    exact mul_nonneg Bpos.le (by positivity)
  obtain ⟨p,hp,_,h⟩ := cadena hm hl.valida he
  have ha : (p.1:ℝ) ≤ N := by exact_mod_cast hl.niveles p hp
  refine h.trans (mul_le_mul_of_nonneg_left ?_ Bpos.le)
  linarith only [ha,hl.cuenta,masa_pos A x,Real.sqrt_nonneg (v x p)]

end
#print axioms inserta
#print axioms cadena
#print axioms suma_lineal
end Listas
