import CodexBDensidadPlazo

/- Codex B · El primer presupuesto con densidad positiva toma
   uno de tres valores. El mismo z sirve en todas las progresiones. -/
namespace CodexBSaltoPlazo
open CodexBClaseComun CodexBPlazoCinco CodexBCasiEnClase CodexBMediaComun
open CodexBDiscrepancia CodexBCifrasMargen CodexBTricotomiaMargen
open CodexBDensidadPlazo IgualdadIdentitaria Filter Topology
open CodexBEntrada (Repite)
open scoped Classical
noncomputable section
variable {z a k r u : ℕ} {μ : ℝ}

def inicio (z : ℕ) := if Identicos z 1 then 1 else if Repite z then 2 else 17

theorem uno (z : ℕ) : inicio z≤1 ↔ Identicos z 1 := by
  unfold inicio
  split_ifs <;> simp_all

theorem dos (z : ℕ) : inicio z≤2 ↔ Repite z := by
  have b : Identicos z 1 → Repite z :=
    fun e=>(CodexBEntrada.clase e).mpr ⟨0,1,rfl⟩
  unfold inicio
  split_ifs <;> simp_all

theorem salta (v : 0<z) (h : Comun (Clase z) μ) (a : ℕ) :
    Comun (Pasa z 5 a) (if inicio z≤a then μ else 0) := by
  rcases tres v with ⟨e,g⟩|⟨r,e,q,g,l,t⟩|⟨r,g⟩
  · rw [inicio,ite_eq_left e]
    split
    · exact llena v h g limites.1 ‹_›
    next u => rw [show a=0 by omega];exact cero _ _
  · rw [inicio,ite_eq_right e,ite_eq_left r]
    split
    · exact llena v h g (t.trans limites.2.2.1) ‹_›
    exact vacia g (limites.2.1.trans l) (by omega)
  have u : ¬Identicos z 1 := fun e=>r ((dos _).mp (((uno _).mpr e).trans (by decide)))
  rw [inicio,ite_eq_right u,ite_eq_right r]
  split
  · exact llena v h g limites.2.2.2.2 ‹_›
  exact vacia g limites.2.2.2.1 (by omega)

theorem tabla (v : 0<z) : ∃ μ, Comun (Clase z) μ ∧ 0<μ ∧
    ∀ a, Comun (Pasa z 4 a) 0 ∧ Comun (Pasa z 5 a) (if inicio z≤a then μ else 0) := by
  obtain ⟨q,g,p⟩ := positiva v
  exact ⟨_,g,p,fun a=>⟨CodexBDensidadPlazo.cuatro z a,salta v g a⟩⟩

def Visible (z a r u : ℕ) :=
  ¬Tendsto (media (sobre (Pasa z 5 a) r u)) atTop (𝓝 0)

theorem visible (v : 0<z) (p : 0<u) :
    Visible z a r u ↔ inicio z≤a := by
  obtain ⟨_,_,g,q⟩ := tabla v
  have h := (q a).2 r u p
  split at h
  next b => exact ⟨fun _=>b,fun _ f=>g.ne (tendsto_nhds_unique f h)⟩
  next b => exact ⟨fun t=>(t h).elim,fun a=>(b a).elim⟩

theorem llega (v : 0<z) (p : 0<u) :
    Visible z 1 r u ↔ LlegaA1 z := by
  rw [visible v p,uno,llega_a_1_iff]

theorem repite (v : 0<z) (p : 0<u) : Visible z 2 r u ↔ Repite z := by
  rw [visible v p,dos]

theorem criterio (r : ℕ) (p : 0<u) : Collatz ↔ ∀ z, 0<z → Visible z 1 r u :=
  forall_congr' fun _=>forall_congr' fun h=>(llega h p).symm

end
end CodexBSaltoPlazo
#print axioms CodexBSaltoPlazo.tabla
#print axioms CodexBSaltoPlazo.visible
#print axioms CodexBSaltoPlazo.llega
#print axioms CodexBSaltoPlazo.repite
#print axioms CodexBSaltoPlazo.criterio
