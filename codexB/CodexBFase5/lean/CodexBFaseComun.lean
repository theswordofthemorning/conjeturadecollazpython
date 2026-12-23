import CodexBComunes18
import CodexBFaseTrece

/- Codex B · Dado un viajero, se conserva su reloj. El único
   impedimento en plazos altos viene de una cola inicial de pares. -/
namespace CodexBFaseComun
open Salidas Reinicios CodexBResiduoTrazo CodexBRelojMixto CodexBTrazo
open CodexBFaseTrece
variable {J K x d w : ℕ}

theorem no_tres {z y : ℕ} (p : Trazo d w z y) (l : 0<w) : y%3≠0 := by
  by_contra e
  have v := (tres z d).mp (by rw [p.1,e])
  obtain ⟨k,r⟩ := v
  have a := (nulo d (x:=z) (y:=3*k)).mpr (by rw [r];ring)
  have := a.2
  have := p.2
  omega

theorem misma (u : Universal J K d w) (v : 0<w) {r : ℕ} (l : r<modulo J K) :
    (∃ z, 0<z ∧ z%modulo J K=r ∧ Trazo d w z (iterar d x)) ↔ ¬3*2^d ∣ x := by
  rw [←tres]
  refine ⟨?_,u r l _⟩
  rintro ⟨_,_,_,p⟩
  exact no_tres p v

theorem padres (p : 238977≤d) {r : ℕ} (l : r<589824) :
    (∃ z, 0<z ∧ z%589824=r ∧ iterar d z=iterar d x ∧ peso d z=18) ↔ ¬3*2^d ∣ x :=
  misma (CodexBComunes18.dieciocho p) (by decide) l

end CodexBFaseComun

#print axioms CodexBFaseComun.misma
#print axioms CodexBFaseComun.padres

