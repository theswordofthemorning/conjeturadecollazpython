import CodexBPrimerasHojas

/- Codex B · La diferencia se obtiene en el límite sumando una vez
   el peso de cada hoja mientras esté en su intervalo. Las dos
   fechas pueden no existir, la de entrada y la de salida. -/
namespace CodexBIntervaloHoja
open Salidas Finset CodexBCancelarV CodexBHojaV CodexBReglasHojas
open CodexBEntrada CodexBMedidaV CodexBFiltroHoja CodexBSumaFiltro
open CodexBReglaV hiding corta
open CodexBPrimerasHojas IgualdadIdentitaria Filter Topology
variable {x y a d c n : ℕ}

def Marca (d x : ℕ) := Temprana d x ∧ ¬ Sola d x
def Queda (x : ℕ) := Primera x ∧ ¬ Minima x

instance (d x : ℕ) : Decidable (Marca d x) := by unfold Marca;infer_instance

theorem intervalo (h : Marca a x) (g : Marca c x) (p : a≤d) (q : d≤c) : Marca d x :=
  ⟨CodexBFiltroHoja.antes g.1 q,fun u=>h.2 (bajo u p)⟩

theorem abierto : Queda x ↔ ∃ a, ∀ d≥a, Marca d x := by
  unfold Queda
  rw [←todas,←CodexBFiltroHoja.unica]
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨a,g⟩ := not_forall.mp h
    exact ⟨a,fun d t=>⟨p d,fun v=>g (bajo v t)⟩⟩
  rintro ⟨a,h⟩
  exact ⟨fun d=>CodexBFiltroHoja.antes (h (max a d) (le_max_left _ _)).1
    (le_max_right _ _),fun t=>(h a le_rfl).2 (t a)⟩

theorem fijo (x : ℕ) : ∃ a, ∀ d≥a, (Marca d x ↔ Queda x) := by
  by_cases g : Queda x
  · obtain ⟨a,f⟩ := abierto.mp g
    exact ⟨a,fun d t=>iff_of_true (f d t) g⟩
  by_cases p : Primera x
  · have u : Minima x := by_contra (fun t=>g ⟨p,t⟩)
    exact ⟨0,fun d _=>iff_of_false (fun h=>h.2 (CodexBFiltroHoja.unica.mpr u d)) g⟩
  obtain ⟨a,h⟩ := not_forall.mp (mt todas.mp p)
  exact ⟨a,fun d t=>iff_of_false (fun u=>h (CodexBFiltroHoja.antes u.1 t)) g⟩

theorem resta (n : ℕ) :
    valor peso (lista Marca n)=maximo (Activas Reloj) peso n-valor peso (lista Sola n) := by
  have h : lista Sola n⊆lista Temprana n :=
    fun _ t=>miembro.mpr ⟨(miembro.mp t).1,implica (miembro.mp t).2⟩
  have f : lista Marca n=lista Temprana n \ lista Sola n := by
    apply Finset.ext
    intro x
    rw [Finset.mem_sdiff]
    simp only [CodexBSumaFiltro.miembro,Marca]
    tauto
  rw [←primero,f,eq_sub_iff_add_eq]
  exact sum_sdiff h

theorem converge :
    Tendsto (fun n=>valor peso (lista Marca n)) atTop (𝓝 (corta-larga)) := by
  have t := (CodexBMedidaV.exacto (CodexBReglasHojas.regla debil) carga).sub
    (CodexBSumaFiltro.converge filtroV)
  rw [solas] at t
  simp_rw [resta]
  exact t

theorem criterio : Collatz ↔ Tendsto (fun n=>valor peso (lista Marca n)) atTop (𝓝 0) := by
  rw [CodexBIgualdadV.iguales,←sub_eq_zero]
  exact ⟨fun h=>h ▸ converge,fun t=>tendsto_nhds_unique converge t⟩

end CodexBIntervaloHoja

#print axioms CodexBIntervaloHoja.intervalo
#print axioms CodexBIntervaloHoja.abierto
#print axioms CodexBIntervaloHoja.fijo
#print axioms CodexBIntervaloHoja.resta
#print axioms CodexBIntervaloHoja.criterio

