import CodexBDosPorCatorce

/- Codex B · Cuenta de pares de padres que se descomponen
   exactamente a mitad del enlace de 28. Se comprueban también
   los dos obstáculos para insertar un padre intermedio. -/
namespace CodexBCuentaCatorce
open Salidas Reinicios CodexBArranque CodexBCorteCatorce CodexBDoceIntermedios
open QuinceMenos
variable {r s a : ℕ}

def emite (r : ℕ) :=
  10≤peso 14 r ∧ (iterar 14 r%108=82 ∨ iterar 14 r%108=58 ∨
    iterar 14 r%108=10 ∨ iterar 14 r%108=22)
instance (r : ℕ) : Decidable (emite r) := by unfold emite;infer_instance

def fuente := pendientes.filter (fun r=>decide (emite r))
def destinos := pendientes.filter (fun s=>decide (columna (s%9)))

set_option maxRecDepth 48000
set_option maxHeartbeats 150000000
set_option Elab.async false

theorem salen : fuente.length=300 := by decide +kernel
theorem llegan : destinos.length=4080 := by decide +kernel
theorem limite : pendientes.all (fun r=>decide (¬Envia r 6 ∧ iterar 2 r%4096≠3455))=true := by
  decide +kernel

attribute [local irreducible] T iterar peso pendientes fuente destinos
set_option maxRecDepth 3000
set_option maxHeartbeats 700000

def pares := fuente ×ˢ destinos
attribute [local irreducible] pares

theorem datos (p : Padre r) : ¬Envia r 6 ∧ iterar 2 r%4096≠3455 :=
  of_decide_eq_true (List.all_eq_true.mp limite _ p)

theorem distintos : pares.Nodup := by
  have h := CodexBPadresAltos.sin_repeticiones
  rw [pares,fuente,destinos]
  exact (h.filter _).product (h.filter _)

theorem cantidad : pares.length=1224000 := by
  rw [pares,List.length_product,salen,llegan]

theorem clase : emite r ↔ ∃ a, fila a ∧ Envia r a := by
  constructor
  · rintro ⟨w,e|e|e|e⟩
    · exact ⟨0,by decide,w,e⟩
    · exact ⟨1,by decide,w,e⟩
    · exact ⟨3,by decide,w,e⟩
    exact ⟨7,by decide,w,e⟩
  rintro ⟨a,m,g⟩
  have e := g.2
  refine ⟨g.1,?_⟩
  rcases m with rfl|rfl|rfl|rfl <;> norm_num [CodexBCorteCatorce.marca] at e <;> omega

theorem pertenece : (r,s)∈pares ↔ Padre r ∧ Padre s ∧ columna (s%9) ∧ ∃ a, fila a ∧ Envia r a := by
  rw [pares,List.mem_product,fuente,destinos,List.mem_filter,List.mem_filter,decide_eq_true_eq,
    decide_eq_true_eq,clase]
  exact ⟨fun ⟨⟨p,h⟩,q,c⟩=>⟨p,q,c,h⟩,fun ⟨p,q,c,h⟩=>⟨⟨p,h⟩,q,c⟩⟩

end CodexBCuentaCatorce
#print axioms CodexBCuentaCatorce.datos
#print axioms CodexBCuentaCatorce.distintos
#print axioms CodexBCuentaCatorce.cantidad
#print axioms CodexBCuentaCatorce.pertenece
