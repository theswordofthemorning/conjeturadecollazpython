import CodexBRecurrenciaDeUves

/- Codex B · El conjunto de posibles orígenes del final por
   33279 tiene exactamente 74 etiquetas en cada clase. -/
namespace CodexBSetentaYCuatro
open Salidas (iterar T)
open Reinicios (peso)
open CodexBArranque CodexBCortesPorPadre CodexBCongruenciaDelCruce
open CodexBCuatroDescartes (Admite)
open CodexBInventarioDePesos
open CodexBCincoCopias (Valida)
open CodexBTablaDePatrones (entrada)
variable {i r t : ℕ}

def acepta (t : ℕ) := decide ((peso 16 t=11 ∧ entrada t) ∨ intermedio t)

set_option maxRecDepth 60000
set_option maxHeartbeats 160000000
set_option Elab.async false

theorem mapa : QuinceMenos.pendientes.all (fun r=>decide
    (opuesto r → peso 16 r=14 → coef r=81 ∧ suma r=77))=true := by decide +kernel

def cuenta (i : ℕ) := (padres i).filter acepta
theorem cero : (cuenta 0).length=74 := by decide +kernel
theorem uno : (cuenta 1).length=74 := by decide +kernel
theorem tres : (cuenta 3).length=74 := by decide +kernel
theorem seis : (cuenta 6).length=74 := by decide +kernel
theorem siete : (cuenta 7).length=74 := by decide +kernel

theorem tamano : [0,1,3,6,7].all (fun i=>(padres i).length==1360)=true := by decide +kernel
attribute [local irreducible] T iterar peso QuinceMenos.pendientes padres entrada cuenta
set_option maxHeartbeats 750000
set_option maxRecDepth 4000

theorem exacta (p : Padre t) : acepta t=true ↔ Admite t := by
  rw [acepta,decide_eq_true_eq]
  constructor
  · rintro (⟨w,e⟩|g)
    · exact (CodexBDoscientosCincuenta.criterio p w).mpr (by rwa [entrada] at e)
    exact CodexBDoscientosCincuenta.doce p g
  intro h
  by_cases w : peso 16 t=11
  · exact .inl ⟨w,by rw [entrada];exact (CodexBDoscientosCincuenta.criterio p w).mp h⟩
  obtain ⟨r,_,a,b,c,d,l⟩ := h
  obtain ⟨u,j⟩ := of_decide_eq_true (List.all_eq_true.mp mapa _ a) b (by omega)
  rw [encaja,u,j,show 81*9=729 by decide] at c
  refine .inr ⟨by omega,?_⟩
  rw [c,show (81*r+77)%729=81*(r%9)+77 by omega]
  rcases CodexBProyectaEntradas.valida a with g|g|g|g|g <;> rw [g] <;> decide

theorem por_clase (p : Valida i) : ((padres i).filter acepta).length=74 := by
  rw [←cuenta]
  rcases p with rfl|rfl|rfl|rfl|rfl
  · exact cero
  · exact uno
  · exact tres
  · exact seis
  exact siete

theorem completo (p : Valida i) : (padres i).length=1360 := by
  have h : i∈([0,1,3,6,7] : List ℕ) := by simpa [Valida] using p
  exact beq_iff_eq.mp (List.all_eq_true.mp tamano _ h)

end CodexBSetentaYCuatro
#print axioms CodexBSetentaYCuatro.mapa
#print axioms CodexBSetentaYCuatro.exacta
#print axioms CodexBSetentaYCuatro.por_clase
#print axioms CodexBSetentaYCuatro.completo
