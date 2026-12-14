/- Partición exacta de una función de las posiciones. -/
import EtiquetasLocales
namespace Camaleonas.Repeticiones
open Salidas Huecos Finset
variable {x n b K : ℕ} {S : Finset Parte}

theorem descomponer (hl : Lectura x n S) (f : ℕ → ℝ) :
    ∑ t ∈ range n, f t = ∑ p ∈ S, ∑ t ∈ Ico p.a (p.a+p.l), f t := by
  let I := fun p : Parte => Ico p.a (p.a+p.l)
  have hu : range n=S.biUnion I := by
    ext t
    constructor
    · intro ht
      obtain ⟨p,⟨hp,hd⟩,_⟩ := hl.unica t (mem_range.mp ht)
      exact mem_biUnion.mpr ⟨p,hp,mem_Ico.mpr hd⟩
    · intro ht
      obtain ⟨p,hp,hd⟩ := mem_biUnion.mp ht
      exact mem_range.mpr ((mem_Ico.mp hd).2.trans_le (hl.palabras p hp).fin)
  have hd : (S:Set Parte).PairwiseDisjoint I := by
    intro p hp q hq hne
    apply disjoint_left.mpr
    intro t ht hv
    exact hne (unica_parte hl hp (mem_Ico.mp ht) hq (mem_Ico.mp hv))
  rw [hu,sum_biUnion hd]

theorem intervalo (b a l : ℕ) :
    ∑ t ∈ Ico a (a+l), 1/((b:ℝ)+t) = masa (b+a) l := by
  rw [sum_Ico_eq_sum_range]
  simp [masa,suma,add_assoc]

theorem masa_total (hl : Lectura x n S) (b : ℕ) :
    masa b n=∑ p ∈ S, masa (b+p.a) p.l := by
  unfold masa suma
  rw [descomponer hl]
  exact sum_congr rfl (fun _ _ => intervalo _ _ _)

theorem resto (p : Parte) (hu : p.h≤p.l) (hb : 0<b) (hk : 0<K) (hc : K*p.h≤b+p.a) :
    masa (b+(p.a+p.l-p.h)) p.h≤1/(K:ℝ) := by
  have ht : (p.h:ℝ)*K≤↑(b+(p.a+p.l-p.h):ℕ) := by
    exact_mod_cast (show p.h*K≤b+(p.a+p.l-p.h) by rw [mul_comm]; omega)
  let z := b+(p.a+p.l-p.h)
  unfold masa suma
  calc
    _ ≤ ∑ _i ∈ range p.h, 1/(z:ℝ) := by
      apply sum_le_sum; intro i _
      exact one_div_le_one_div_of_le (by unfold z; positivity) (by unfold z; simp)
    _ = (p.h:ℝ)/z := by simp [div_eq_mul_inv]
    _ ≤ _ := (div_le_div_iff₀ (by unfold z; positivity) (by positivity)).mpr
      (by rw [one_mul]; exact ht)

#print axioms descomponer
#print axioms masa_total
#print axioms resto
end Camaleonas.Repeticiones
