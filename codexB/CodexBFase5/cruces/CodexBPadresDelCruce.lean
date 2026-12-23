import CodexBPasoPor33279

/- Codex B · Para llevar una comparación hasta el último bit o
   trito se elige una pareja con diferencia de pesos exactamente dos. -/
namespace CodexBPadresDelCruce
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBCortesPorPadre CodexBCongruenciaDelCruce
open QuinceMenos
variable {r t : ℕ}

def Pareja (t r : ℕ) := Padre t ∧ Padre r ∧ opuesto r ∧ encaja t r ∧
    peso 16 r=peso 16 t+2 ∧ (peso 16 t=11 ∨ peso 16 t=12)
instance (t r : ℕ) : Decidable (Pareja t r) := by unfold Pareja Padre;infer_instance

def previo (r : ℕ) :=
  if r=70683 then 11007 else if r=93951 then 11935 else if r=97383 then 5223
  else if r=159487 then 2715 else if r=162919 then 42751 else if r=267291 then 48255
  else if r=293991 then 95871 else if r=332827 then 3615 else if r=356095 then 8319
  else if r=463899 then 5403 else if r=487167 then 42111 else if r=490599 then 159 else 3375

def rival (t : ℕ) :=
  let g := 4*iterar 16 t%729
  if g=77 then 93951 else if g=158 then 356095 else if g=563 then 487167 else 159487

set_option maxRecDepth 63000
set_option maxHeartbeats 275000000
set_option Elab.async false

theorem trece : (pendientes.filter (fun r=>decide (opuesto r))).all
    (fun r=>decide (Pareja (previo r) r))=true := by decide +kernel
def cumple (t r : ℕ) := opuesto r ∧ encaja t r ∧ peso 16 r=peso 16 t+2 ∧
    (peso 16 t=11 ∨ peso 16 t=12)
instance (t r : ℕ) : Decidable (cumple t r) := by unfold cumple;infer_instance

theorem medios : (pendientes.filter (fun t=>decide (intermedio t))).all
    (fun t=>decide (cumple t (rival t)))=true := by decide +kernel
theorem cuatro : Padre 93951 ∧ Padre 356095 ∧ Padre 487167 ∧ Padre 159487 :=
  by unfold Padre;decide +kernel
theorem concreta : Pareja 11935 93951 := by decide +kernel

attribute [local irreducible] T iterar peso pendientes
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

theorem desde (p : Padre t) (h : intermedio t) : Pareja t (rival t) :=
  ⟨p,by
    unfold rival;dsimp only
    obtain ⟨a,b,c,d⟩ := cuatro
    split_ifs <;> assumption,
    of_decide_eq_true (List.all_eq_true.mp medios _
      (List.mem_filter.mpr ⟨p,decide_eq_true h⟩))⟩
theorem hasta (p : Padre r) (h : opuesto r) : Pareja (previo r) r :=
  of_decide_eq_true (List.all_eq_true.mp trece _
    (List.mem_filter.mpr ⟨p,decide_eq_true h⟩))

end CodexBPadresDelCruce
#print axioms CodexBPadresDelCruce.trece
#print axioms CodexBPadresDelCruce.medios
#print axioms CodexBPadresDelCruce.concreta
#print axioms CodexBPadresDelCruce.desde
#print axioms CodexBPadresDelCruce.hasta
