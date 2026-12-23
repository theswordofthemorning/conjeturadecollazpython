import CodexBPeriodoMinimo

/- Codex B · R52. Número de unidades de catorce y número de tritos
   que hay que conservar en cada padre para la red de R50. -/
namespace CodexBCortesPorPadre
open Salidas Reinicios QuinceMenos CodexBArranque CodexBCuentaCatorce
open CodexBNudoDeV (En)

def opuesto (r : ℕ) := r%65536=5147 ∨ (r%65536=28415 ∧ r%9≠3) ∨
    (r%65536=31847 ∧ r%9≠7)
def corto (r : ℕ) := r%65536=33279 ∧ r%9≠7
def intermedio (r : ℕ) := peso 16 r=12 ∧
    4*iterar 16 r%729 ∈ ([77,158,320,563,644] : List ℕ)
instance (r : ℕ) : Decidable (opuesto r) := by unfold opuesto;infer_instance
instance (r : ℕ) : Decidable (corto r) := by unfold corto;infer_instance
instance (r : ℕ) : Decidable (intermedio r) := by unfold intermedio;infer_instance

def unidades (r : ℕ) := if opuesto r then 2 else if peso 16 r=11 then 7 else
    if intermedio r then 3 else if corto r then 1 else 0
def cifras (r : ℕ) := if opuesto r then 67 else 23
def periodo (r : ℕ) := 2^(14*unidades r)*3^cifras r

def control (r g : ℕ) :=
    (g%243∈([23,50,104,185,212] : List ℕ) → 12≤peso 16 r ∧ g%243≠212) ∧
    g%729≠320 ∧ g%243≠220 ∧ (opuesto r → 13≤peso 16 r) ∧
    (corto r → peso 16 r=12 ∧ ¬intermedio r)
instance (r g : ℕ) : Decidable (control r g) := by unfold control;infer_instance

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 65000 in
theorem verificada : pendientes.all (fun r=>decide (control r (4*iterar 16 r)))=true :=
  by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 55000 in
theorem cortas : fuente.all (fun m=>decide
    ((iterar 2 m%4096∈([3455,1215,2719,1983,1951] : List ℕ) → peso 16 m=11) ∧
      peso 16 m=peso 14 m+1))=true := by decide +kernel

attribute [local irreducible] T iterar peso pendientes fuente
variable {r x : ℕ}

theorem datos (p : Padre r) : control r (4*iterar 16 r) :=
  of_decide_eq_true (List.all_eq_true.mp verificada _ p)

theorem limites (r : ℕ) : unidades r≤7 ∧ 23≤cifras r := by
  unfold unidades cifras;split_ifs <;> omega

theorem once (p : Padre r) (h : peso 16 r=11) : unidades r=7 := by
  have w : ¬opuesto r := fun t=>by have := (datos p).2.2.2.1 t;omega
  rw [unidades,ite_eq_right w,ite_eq_left h]

theorem tres (p : Padre r) (h : intermedio r) : unidades r=3 := by
  have i := h.1
  have w : ¬opuesto r := fun t=>by have := (datos p).2.2.2.1 t;omega
  rw [unidades,ite_eq_right w,ite_eq_right (by omega),ite_eq_left h]

theorem una (p : Padre r) (h : corto r) : unidades r=1 := by
  obtain ⟨i,j⟩ := (datos p).2.2.2.2 h
  have w : ¬opuesto r := fun t=>by have := (datos p).2.2.2.1 t;omega
  rw [unidades,ite_eq_right w,ite_eq_right (by omega),ite_eq_right j,ite_eq_left h]

theorem dos (h : opuesto r) : unidades r=2 ∧ cifras r=67 := by
  rw [unidades,cifras,ite_eq_left h,ite_eq_left h];exact ⟨rfl,rfl⟩

end CodexBCortesPorPadre
#print axioms CodexBCortesPorPadre.verificada
#print axioms CodexBCortesPorPadre.cortas
#print axioms CodexBCortesPorPadre.limites
#print axioms CodexBCortesPorPadre.once
#print axioms CodexBCortesPorPadre.tres
#print axioms CodexBCortesPorPadre.una
#print axioms CodexBCortesPorPadre.dos
