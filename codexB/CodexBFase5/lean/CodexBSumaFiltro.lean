import CodexBFiltroHoja

/- Codex B · Las listas que se forman admitiendo cada hoja
   por separado son válidas y su suma tiene límite. -/
namespace CodexBSumaFiltro
open Salidas Finset CodexBHojaV CodexBReglasHojas CodexBReglaV
open CodexBMedidaV CodexBFiltroHoja Filter Topology
variable {s : Finset ℕ} {x y i j d n : ℕ} {P : ℕ → ℕ → Prop}

structure Filtro (P : ℕ → ℕ → Prop) : Prop where
  baja : ∀ ⦃d x i⦄, P d x → i≤d → P i x
  temprana : ∀ ⦃d x⦄, P d x → Temprana d x

def Cada (P : ℕ → ℕ → Prop) (d : ℕ) (s : Finset ℕ) := ∀ x∈s, P d x

theorem filtroR : Filtro Temprana := ⟨fun _ _ _ p l=>antes p l,fun _ _ h=>h⟩
theorem filtroV : Filtro Sola := ⟨fun _ _ _ p l=>bajo p l,fun _ _ h=>implica h⟩

theorem regla (f : Filtro P) : Regla (Cada P) := by
  refine ⟨fun _ _ h=>by simp at h,fun _ _ _ _ p q l _ h=>f.baja (p _ (q h)) l,?_⟩
  exact fun _ _ p _ h _ g=>CodexBFiltroHoja.reloj (f.temprana (p _ h)) (f.temprana (p _ g))

def lista (P : ℕ → ℕ → Prop) [∀ d x, Decidable (P d x)] (n : ℕ) :=
  (range (32^n)).filter (P (5*n))

variable [∀ d x, Decidable (P d x)]

theorem miembro : x∈lista P n ↔ x<32^n ∧ P (5*n) x := by
  simp only [lista,mem_filter,mem_range]

theorem apta (f : Filtro P) (n : ℕ) : Apta (Cada P) n (lista P n) :=
  ⟨fun _ h=>⟨positiva (f.temprana (miembro.mp h).2).1,(miembro.mp h).1⟩,
    fun _ h=>(miembro.mp h).2⟩

theorem igual (f : Filtro P) (n : ℕ) : valor peso (lista P n)=maximo (Cada P) peso n := by
  refine le_antisymm (domina peso (apta f n)) ?_
  obtain ⟨s,h,e⟩ := testigo (regla f) peso n
  rw [e]
  exact sum_le_sum_of_subset_of_nonneg (fun _ t=>miembro.mpr ⟨(h.1 _ t).2,h.2 _ t⟩)
    (fun _ _ _=>(precio _).le)

theorem converge (f : Filtro P) :
    Tendsto (fun n=>valor peso (lista P n)) atTop (𝓝 (limite (Cada P) peso)) := by
  simpa only [igual f] using (CodexBMedidaV.exacto (regla f) carga)

end CodexBSumaFiltro

#print axioms CodexBSumaFiltro.regla
#print axioms CodexBSumaFiltro.igual
#print axioms CodexBSumaFiltro.converge

