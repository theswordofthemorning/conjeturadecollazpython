import CodexBPatronPropio

/- Codex B · En peso once, nueve restos de cinco tritos deciden
   si el padre puede preceder a 33279 con diferencia de pesos dos. -/
namespace CodexBDoscientosCincuenta
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBCortesPorPadre CodexBCongruenciaDelCruce
open CodexBCuatroDescartes CodexBPadresDelCruce QuinceMenos
variable {r t g : ℕ}

def lista : List ℕ := [197,112,58,35,193,224,116,31,62]

def elige (g : ℕ) :=
  if g=197 then 70683 else if g=112 then 97383 else if g=58 then 162919
  else if g=35 then 267291 else if g=193 then 293991 else if g=224 then 332827
  else if g=116 then 463899 else if g=31 then 490599 else 529435

def coincide (r g : ℕ) := Padre r ∧ opuesto r ∧ peso 16 r=13 ∧ coef r=27 ∧ (27*r+suma r)%243=g
instance (r g : ℕ) : Decidable (coincide r g) := by unfold coincide Padre;infer_instance

set_option maxRecDepth 65000
set_option maxHeartbeats 220000000
set_option Elab.async false

theorem ida : pendientes.all (fun r=>decide (opuesto r → peso 16 r=13 →
    coef r=27 ∧ (27*r+suma r)%243∈lista))=true := by decide +kernel

theorem vuelta : lista.all (fun g=>decide (coincide (elige g) g))=true := by decide +kernel

attribute [local irreducible] T iterar peso pendientes lista
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

theorem criterio (p : Padre t) (h : peso 16 t=11) :
    Admite t ↔ 4*iterar 16 t%243∈lista := by
  constructor
  · rintro ⟨r,_,q,g,e,i,_⟩
    obtain ⟨d,b⟩ := of_decide_eq_true (List.all_eq_true.mp ida _ q) g (by omega)
    rw [encaja,d,show 27*9=243 by decide] at e
    rwa [e]
  intro v
  obtain ⟨q,g,i,d,c⟩ := of_decide_eq_true (List.all_eq_true.mp vuelta _ v)
  exact ⟨_,p,q,g,by rw [encaja,d,show 27*9=243 by decide,c],by omega,.inl h⟩

theorem doce (p : Padre t) (h : intermedio t) : Admite t := ⟨_,desde p h⟩

end CodexBDoscientosCincuenta
#print axioms CodexBDoscientosCincuenta.ida
#print axioms CodexBDoscientosCincuenta.vuelta
#print axioms CodexBDoscientosCincuenta.criterio
#print axioms CodexBDoscientosCincuenta.doce
