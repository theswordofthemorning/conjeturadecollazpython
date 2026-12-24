import CodexBAvocetasQuince

/- Codex B · R647 · Avocetas. En estas quince columnas copiadas el plazo óptimo exige las tres opciones. Cada una tiene un testigo forzoso. -/
namespace CodexBAvocetasTresCambios
open CodexBAvocetasCertificado CodexBAvocetasQuince

def Libre (r h : ℕ) := ∀ i, 0 < i → i≤15 → ∃ k<3, Juntas k h (rama i r)
def Fijo (r h : ℕ) := ∃ k<3, ∀ i, 0 < i → i≤15 → Juntas k h (rama i r)
def forzoso (k : ℕ) := if k=0 then 9 else if k=1 then 11 else 5

theorem opciones : ∀ i<16, 0 < i → ∃ k<3, plazo i k≤70 := by decide +kernel
theorem segunda : ∀ i<16, 0 < i → plazo i 1≤74 := by decide +kernel
theorem nueve : ∀ k<3, 70≤plazo 9 k := by decide +kernel
theorem tres : ∀ k<3, 74≤plazo 9 k ∨ 74≤plazo 13 k := by decide +kernel

theorem libre (r h : ℕ) : Libre r h ↔ 6*r+70≤h := by
  constructor
  · intro b
    obtain ⟨k,g,o⟩ := b 9 (by decide) (by decide)
    have t := (exactos (by decide) (by decide) g r h).mp o
    have u := nueve k g
    omega
  intro l i p u
  obtain ⟨k,g,o⟩ := opciones i (by omega) p
  exact ⟨k,g,(exactos p u g r h).mpr (by omega)⟩

theorem fijo (r h : ℕ) : Fijo r h ↔ 6*r+74≤h := by
  constructor
  · rintro ⟨k,g,b⟩
    have t := (exactos (i:=9) (by decide) (by decide) g r h).mp (b _ (by decide) (by decide))
    have u := (exactos (i:=13) (by decide) (by decide) g r h).mp (b _ (by decide) (by decide))
    have o := tres k g
    omega
  intro l
  refine ⟨1,by decide,fun i p u=>?_⟩
  have b := segunda i (by omega) p
  exact (exactos p u (by decide) r h).mpr (by omega)

theorem testigos : ∀ k<3, 0 < forzoso k ∧ forzoso k≤15 ∧
    ∀ j<3, (plazo (forzoso k) j≤70 ↔ j=k) := by decide +kernel

theorem exige {k j : ℕ} (t : k<3) (u : j<3) (r : ℕ) :
    Juntas j (6*r+70) (rama (forzoso k) r) ↔ j=k := by
  obtain ⟨p,v,w⟩ := testigos k t
  rw [exactos p v u,Nat.add_le_add_iff_left]
  exact w j u

end CodexBAvocetasTresCambios
#print axioms CodexBAvocetasTresCambios.opciones
#print axioms CodexBAvocetasTresCambios.segunda
#print axioms CodexBAvocetasTresCambios.nueve
#print axioms CodexBAvocetasTresCambios.tres
#print axioms CodexBAvocetasTresCambios.libre
#print axioms CodexBAvocetasTresCambios.fijo
#print axioms CodexBAvocetasTresCambios.testigos
#print axioms CodexBAvocetasTresCambios.exige
