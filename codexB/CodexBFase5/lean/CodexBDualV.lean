import CodexBEmpaque

/- Codex B · Un reparto no negativo sobre los sitios da una cota
   superior si cada tramo recibe al menos el peso de su inicio.
   Una lista de tramos disjuntos que iguale el reparto es óptima. -/
namespace CodexBDualV
open Salidas Finset CodexBReglaV CodexBCancelarV CodexBHojaV CodexBReglasHojas
open CodexBEmpaque CodexBMedidaV
variable {s a : Finset ℕ} {x y z d n : ℕ} {w p : ℕ → ℝ}

noncomputable def toma (d : ℕ) (p : ℕ → ℝ) (x z : ℕ) :=
  if z∈tramo d x then p z else 0

theorem sitio (g : Separadas d s) (h : 0≤p z) :
    (∑ x∈s, toma d p x z) ≤ p z := by
  by_cases t : ∃ x∈s, z∈tramo d x
  · obtain ⟨x,b,c⟩ := t
    rw [sum_eq_single_of_mem x b]
    · simp [toma,c]
    intro y e f
    have u : z∉tramo d y := fun l=>f (sitios g e b l c)
    simp [toma,u]
  push Not at t
  exact (sum_eq_zero (fun x b=>by simp [toma,t x b])).le.trans h

theorem cota (g : Separadas d s) (h : ∀ z∈a, 0≤p z)
    (f : ∀ x∈s, w x≤ ∑ z∈a, toma d p x z) : valor w s≤valor p a := by
  unfold valor
  apply (sum_le_sum f).trans
  rw [sum_comm]
  exact sum_le_sum (fun z m=>sitio g (h z m))

theorem acota (h : ∀ z∈a, 0≤p z)
    (f : ∀ x, Apta (Activas Cancela) n {x} → w x≤ ∑ z∈a, toma (5*n) p x z) :
    maximo (Activas Cancela) w n≤valor p a := by
  obtain ⟨s,r,e⟩ := testigo (regla fuerte) w n
  rw [e]
  apply cota ((equiv (fun x b=>(r.2.2 x b).1)).mp r.2.1) h
  intro x b
  have u : ({x} : Finset ℕ)⊆s := singleton_subset_iff.mpr b
  exact f x ⟨fun y v=>r.1 y (u v),(regla fuerte).menos r.2 u le_rfl⟩

theorem optimo (h : ∀ z∈a, 0≤p z)
    (f : ∀ x, Apta (Activas Cancela) n {x} → w x≤ ∑ z∈a, toma (5*n) p x z)
    (r : Apta (Activas Cancela) n s) (e : valor p a=valor w s) :
    maximo (Activas Cancela) w n=valor w s :=
  le_antisymm ((acota h f).trans_eq e) (domina w r)

end CodexBDualV

#print axioms CodexBDualV.cota
#print axioms CodexBDualV.optimo

