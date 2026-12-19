import Deslizantes

/-!
  Se pueden elegir los tramos después de mirar la trayectoria, con
  huecos, solapes y cambios de fase arbitrarios. Se cobran posiciones
  distintas. Cada tramo pierde a lo sumo d−1 en su extremo derecho.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}

variable {S : Finset (ℕ × ℕ)}

theorem sigue_copia (h : copia (i+d) x) : copia d (iterar i x) := by
  induction i generalizing x with
  | zero => simpa [iterar] using h
  | succ i ih =>
    rw [iterar]
    apply ih
    obtain ⟨g,hg,he⟩ := h
    rw [Nat.succ_add,←sigue,Sigue] at he
    exact ⟨_,vueltas.2 g hg,(sigue ..).mp he.2⟩

theorem interna (hj : i≤j) (ht : j+d≤t) (h : copia (t-i) (iterar i x)) :
    copia d (iterar j x) := by
  rw [←Nat.add_sub_of_le hj,tirada]
  apply sigue_copia
  obtain ⟨g,hg,he⟩ := h
  exact ⟨g,hg,dvd_trans (Nat.pow_dvd_pow _ (by omega : j-i+d≤t-i)) he⟩

def tramos (x k : ℕ) (S : Finset (ℕ × ℕ)) :=
  ∀ p∈S, p.1≤p.2 ∧ p.2≤k ∧ copia (p.2-p.1) (iterar p.1 x)

def cubiertas (S : Finset (ℕ × ℕ)) := S.biUnion (fun p => Ico p.1 p.2)

theorem precio (hd : 0<d) (h : tramos x k S) :
    #(cubiertas S) ≤ #(puntos (copia d) (k-(d-1)) x) + #S*(d-1) := by
  let E := fun p : ℕ × ℕ => Ico (p.2-(d-1)) p.2
  have hs : cubiertas S ⊆ puntos (copia d) (k-(d-1)) x ∪ S.biUnion E := by
    intro j hj
    obtain ⟨p,hp,hj⟩ := mem_biUnion.mp hj
    obtain ⟨hl,hr⟩ := mem_Ico.mp hj
    obtain ⟨_,hk,hc⟩ := h p hp
    rw [mem_union]
    by_cases ht : j+d≤p.2
    · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),interna hl ht hc⟩)
    exact Or.inr (mem_biUnion.mpr ⟨p,hp,mem_Ico.mpr ⟨by omega,hr⟩⟩)
  apply (card_le_card hs).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _p ∈ S, (d-1) := by
      apply sum_le_sum
      intro p _
      rw [show E p = Ico (p.2-(d-1)) p.2 by rfl,Nat.card_Ico]
      omega
    _ = _ := by simp

theorem cobertura (hd : 6≤d) (he : 0<ε) (ha : equilibrada (copia d) d ε k x)
    (h : tramos x k S) :
    (#(cubiertas S):ℝ) < k*(15/2^d+ε) + (#S:ℝ)*↑(d-1) := by
  apply lt_of_le_of_lt _ (add_lt_add_left (parcial hd he ha) ((#S:ℝ)*↑(d-1)))
  exact_mod_cast precio (d:=d) (by omega) h

theorem quince (ha : equilibrada (copia 6) 6 (1/64) k x)
    (h : tramos x k S) :
    4*#(cubiertas S) < k+20*#S := by
  have ht := cobertura (by decide) (by norm_num) ha h
  norm_num at ht
  have : 4*(#(cubiertas S):ℝ) < k+20*(#S:ℝ) := by linarith only [ht]
  exact_mod_cast this

theorem cambios (ha : equilibrada (copia 6) 6 (1/64) k x)
    (h : tramos x k S) (ht : range k ⊆ cubiertas S) : 3*k<20*#S := by
  have := quince ha h
  have := card_le_card ht
  rw [card_range] at this
  omega

#print axioms sigue_copia
#print axioms interna
#print axioms precio
#print axioms cobertura
#print axioms quince
#print axioms cambios
end
end Baile
