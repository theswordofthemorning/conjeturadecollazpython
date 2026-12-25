import CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo

/- Codex B · R2088 · Avocetas. Un árbol inverso finito certifica la ausencia de todo socio menor en el cuadrado, y el período la extiende a una progresión. -/
namespace CodexBAvocetasElArbolInversoCompruebaLosDosRelojes
open Salidas (iterar T sumar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Dentro)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo (periodo desde)

def visita (n : ℕ) : ℕ → ℕ → Bool
  | 0,z => decide (z<n)
  | k+1,z => decide (z<n) || visita n k (2*z) ||
      (decide (z%3=2) && visita n k ((2*z-1)/3))

variable {n k d x z H j : ℕ}

theorem cubre (l : x<n) (a : j≤k) (v : iterar j x=z) : visita n k z=true := by
  induction k generalizing j z with
  | zero =>
    rw [show j=0 by omega] at v
    change x=z at v
    exact decide_eq_true (v ▸ l)
  | succ k ih =>
    rw [visita,Bool.or_eq_true,Bool.or_eq_true,Bool.and_eq_true]
    cases j with
    | zero =>
      change x=z at v
      exact Or.inl (Or.inl (decide_eq_true (v ▸ l)))
    | succ j =>
      rw [sumar] at v
      change T (iterar j x)=z at v
      unfold T at v
      split at v
      · exact Or.inl (Or.inr (ih (by omega : j≤k) (by omega)))
      · exact Or.inr ⟨decide_eq_true (by omega),ih (by omega : j≤k) (by omega)⟩

def cuadro (n H : ℕ) :=
  (List.range (H+1)).any (fun d=>visita n H (iterar d n))

theorem ausente (e : cuadro n H=false) : ¬Dentro n H H := by
  rintro ⟨d,t,k,a,x,l,w⟩
  have : cuadro n H=true := List.any_eq_true.mpr
    ⟨d,List.mem_range.mpr (by omega),cubre l a w⟩
  simp [e] at this

theorem repite (l : borde H<n) (e : cuadro n H=false) (q : ℕ) :
    ¬Dentro (n+periodo H H*q) H H :=
  fun u=>ausente e ((desde l le_rfl le_rfl le_rfl le_rfl q).mp u)

end CodexBAvocetasElArbolInversoCompruebaLosDosRelojes
#print axioms CodexBAvocetasElArbolInversoCompruebaLosDosRelojes.cubre
#print axioms CodexBAvocetasElArbolInversoCompruebaLosDosRelojes.ausente
#print axioms CodexBAvocetasElArbolInversoCompruebaLosDosRelojes.repite
