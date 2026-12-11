import VicunasCorte

namespace VicunasMenores

def SitioDeUnion (x : ℕ) : Prop := x % 9 = 2 ∨ x % 9 = 8

theorem entrada_en_tres (x : ℕ) (unidad : x % 3 ≠ 0) :
    ∃ j ≤ 3, SitioDeUnion (I j x) := by
  have tabla : ∀ r : Fin 72, r.val % 3 ≠ 0 →
      ∃ j : Fin 4, (I j.val r.val) % 9 = 2 ∨ (I j.val r.val) % 9 = 8 := by decide
  let r : Fin 72 := ⟨x % 72, by omega⟩
  have hr : r.val % 3 ≠ 0 := by dsimp [r]; omega
  obtain ⟨j, hj⟩ := tabla r hr
  have limite := j.isLt
  refine ⟨j.val, by omega, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, 72 = 2^j.val*(9*m) := by
    rcases (show j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 by omega) with h|h|h|h
    · exact ⟨8, by rw [h]; decide⟩
    · exact ⟨4, by rw [h]; decide⟩
    · exact ⟨2, by rw [h]; decide⟩
    · exact ⟨1, by rw [h]; decide⟩
  have descomp : x = r.val + 2^j.val*(9*m*(x/72)) := by
    rw [← Nat.mul_assoc, ← hm]
    exact (Nat.mod_add_div x 72).symm
  have ht := (traslado j.val r.val (9*m*(x/72))).1
  rw [← descomp] at ht
  unfold SitioDeUnion
  rw [ht, show 3^(S j.val r.val)*(9*m*(x/72)) = 9*(3^(S j.val r.val)*m*(x/72)) by ring]
  omega

theorem padres_unitarios (x y : ℕ) (hx : x % 3 ≠ 0) :
    T x = y ↔ x = 2*y ∨ (SitioDeUnion y ∧ 3*x+1 = 2*y) := by
  unfold T SitioDeUnion
  split <;> omega

theorem dos_entradas (y : ℕ) :
    SitioDeUnion y ↔ ∃ a b, a % 3 ≠ 0 ∧ b % 3 ≠ 0 ∧ a ≠ b ∧ T a = y ∧ T b = y := by
  constructor
  · intro hy
    refine ⟨2*y, (2*y-1)/3, ?_, ?_, ?_, ?_, ?_⟩ <;>
      unfold SitioDeUnion at hy
    · omega
    · omega
    · omega
    · unfold T; split <;> omega
    · unfold T; split <;> omega
  · rintro ⟨a,b,ha,hb,hab,h₁,h₂⟩
    have c₁ := (padres_unitarios a y ha).mp h₁
    have c₂ := (padres_unitarios b y hb).mp h₂
    by_contra hn
    simp [hn] at c₁ c₂
    exact hab (c₁.trans c₂.symm)

end VicunasMenores

#print axioms VicunasMenores.entrada_en_tres

#print axioms VicunasMenores.dos_entradas
