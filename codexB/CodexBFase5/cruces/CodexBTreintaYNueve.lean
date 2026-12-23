import CodexBTablaDePatrones

/- Codex B · Todos los índices de los 6800 padres quedan
   representados por 39 secuencias de veredictos. La suma es fija
   en cada padre, incluso cuando t recorre todos los naturales. -/
namespace CodexBTreintaYNueve
open QuinceMenos CodexBArranque CodexBTablaDePatrones CodexBPatronPropio
variable {r i : ℕ}

def tramo (i : ℕ) := ((pendientes.drop i).take 680).all bien

theorem une (h : tramo i=true) (p : (pendientes.drop (i+680)).all bien=true) :
    (pendientes.drop i).all bien=true := by
  change ((pendientes.drop i).take 680).all bien=true at h
  rw [←List.take_append_drop 680 (pendientes.drop i),List.all_append,List.drop_drop,h,p]
  rfl

set_option maxHeartbeats 240000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem c0 : tramo 0=true := by decide +kernel
private theorem c1 : tramo 680=true := by decide +kernel
private theorem c2 : tramo 1360=true := by decide +kernel
private theorem c3 : tramo 2040=true := by decide +kernel
private theorem c4 : tramo 2720=true := by decide +kernel
private theorem c5 : tramo 3400=true := by decide +kernel
private theorem c6 : tramo 4080=true := by decide +kernel
private theorem c7 : tramo 4760=true := by decide +kernel
private theorem c8 : tramo 5440=true := by decide +kernel
private theorem c9 : tramo 6120=true := by decide +kernel

theorem completa : pendientes.all bien=true := by
  change (pendientes.drop 0).all bien=true
  apply une c0
  apply une c1
  apply une c2
  apply une c3
  apply une c4
  apply une c5
  apply une c6
  apply une c7
  apply une c8
  apply une c9
  rw [List.drop_eq_nil_of_le (by rw [QuinceMenos.cuenta])]
  rfl

attribute [local irreducible] pendientes modelos modelo
set_option maxRecDepth 4000
set_option maxHeartbeats 650000

theorem representado (p : Padre r) : modelo r∈modelos ∧ Padre (modelo r) ∧
    ∃ d<2^98*3^23, Identicos r (modelo r) d := by
  have h := List.all_eq_true.mp completa r p
  rw [bien,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at h
  have q := padre h.1
  refine ⟨h.1,q,?_⟩
  rcases suficiente p q h.2 with e|e
  · exact ⟨0,by decide,fun t=>by rw [←e,add_zero]⟩
  exact patron p q e

theorem treinta_y_nueve : modelos.length=39 ∧ modelos.Nodup ∧
    ∀ r, Padre r → ∃ s∈modelos, Padre s ∧ ∃ d, ∀ t,
      CodexBRedDeOmar.Minima (P r t) ↔ CodexBRedDeOmar.Minima (P s (t+d)) := by
  refine ⟨CodexBTablaDePatrones.cuenta.1,CodexBTablaDePatrones.cuenta.2,fun r p=>?_⟩
  obtain ⟨a,b,d,_,f⟩ := representado p
  exact ⟨_,a,b,d,f⟩

end CodexBTreintaYNueve
#print axioms CodexBTreintaYNueve.completa
#print axioms CodexBTreintaYNueve.representado
#print axioms CodexBTreintaYNueve.treinta_y_nueve
