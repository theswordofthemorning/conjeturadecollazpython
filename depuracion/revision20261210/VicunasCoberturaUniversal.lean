import VicunasMenores

namespace VicunasMenores.Cobertura

def Llega (m : ℕ) : Prop := ∃ h, I h m = 1

def TieneVisita (m : ℕ) : Prop :=
  ∃ a, 0 < a ∧ a < m ∧ ∃ j h, I j m = I h a

theorem llega_paso (m : ℕ) : Llega (T m) ↔ Llega m := by
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h+1, hh⟩
  · rintro ⟨h, hh⟩
    cases h with
    | zero =>
      change m = 1 at hh
      subst m
      exact ⟨1, rfl⟩
    | succ h => exact ⟨h, hh⟩

theorem llega_iterado (h m : ℕ) : Llega (I h m) ↔ Llega m := by
  induction h generalizing m with
  | zero => rfl
  | succ h ih => exact (ih (T m)).trans (llega_paso m)

/-- Fuera de dos restos hay un encuentro con un menor en a lo sumo dos pasos. -/
theorem visita_fuera (m : ℕ) (hm : 1 < m)
    (h3 : m % 12 ≠ 3) (h7 : m % 12 ≠ 7) : TieneVisita m := by
  by_cases par : m % 2 = 0
  · refine ⟨m/2, by omega, by omega, 1, 0, ?_⟩
    simp [I, T, par]
  by_cases h1 : m % 4 = 1
  · let k := m/4
    have forma : m = 4*k+1 := by dsimp [k]; omega
    have hk : 0 < k := by omega
    have p : T (4*k+1) = 6*k+2 := by unfold T; split <;> omega
    have q : T (6*k+2) = 3*k+1 := by unfold T; split <;> omega
    exact ⟨3*k+1, by omega, by omega, 2, 0, by simp only [forma, I, p, q]⟩
  · let k := m/12
    have forma : m = 12*k+11 := by dsimp [k]; omega
    have p : T (8*k+7) = 12*k+11 := by unfold T; split <;> omega
    exact ⟨8*k+7, by omega, by omega, 0, 1, by simpa only [I, p] using forma⟩

/-- La hipótesis pendiente exige una visita a cada miembro de las dos clases. -/
theorem criterio_dos_restos :
    (∀ m, 0 < m → Llega m) ↔
    (∀ m, (m % 12 = 3 ∨ m % 12 = 7) → TieneVisita m) := by
  constructor
  · intro todos m hr
    obtain ⟨j, hj⟩ := todos m (by omega)
    exact ⟨1, by decide, by omega, j, 0, hj⟩
  · intro resto m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_cases base : m = 1
      · exact ⟨0, base⟩
      have visita : TieneVisita m := by
        by_cases hr : m % 12 = 3 ∨ m % 12 = 7
        · exact resto m hr
        · exact visita_fuera m (by omega) (by omega) (by omega)
      obtain ⟨a, ha, ham, j, h, cita⟩ := visita
      apply (llega_iterado j m).mp
      rw [cita]
      exact (llega_iterado h a).mpr (ih a ham ha)

end VicunasMenores.Cobertura

#print axioms VicunasMenores.Cobertura.visita_fuera
#print axioms VicunasMenores.Cobertura.criterio_dos_restos
