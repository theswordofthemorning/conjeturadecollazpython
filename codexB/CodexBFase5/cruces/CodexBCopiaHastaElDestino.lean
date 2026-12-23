import CodexBMinimosPorDestino
import CodexBRetrocesoDeUnaClase
import CodexBPeriodoDeRed

/- Codex B · Copia una ruta hasta un punto prefijado. El paso
   respeta simultáneamente el período de las 39 plantillas y el
   de las decisiones de paso en la red de 44. -/
namespace CodexBCopiaHastaElDestino
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBRedDeOmar (Minima)
open CodexBEncuentroDieciseis (viajero)
open CodexBRedPorPrimerCorte (sigue)
open CodexBVentanaPorCortes (visto)
open CodexBRetrocesoDeUnaClase (permanece libre_iff)
open CodexBPeriodoDeRed (D pasa)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y z w n j i : ℕ}

def B := 589824*D
def copia (w j n : ℕ) := w+2^j*(B*n)

theorem paso (e : x ≡ y [MOD B]) : visto 44 x ↔ visto 44 y := by
  have u : 3^43*589824∣B := by decide
  have h := e.of_dvd u
  apply not_iff_not.mp
  rw [←libre_iff,←libre_iff]
  exact ⟨fun a=>permanece a le_rfl h.symm,fun a=>permanece a le_rfl h⟩

theorem resto (w j n : ℕ) : w ≡ copia w j n [MOD B] := by
  rw [copia,Nat.modEq_iff_dvd' (by omega),Nat.add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem mantiene (p : viajero w) (j n : ℕ) :
    viajero (copia w j n) ∧ (Minima (copia w j n) ↔ Minima w) := by
  have u := resto w j n
  have l : w%589824=copia w j n%589824 := u.of_dvd (dvd_mul_right _ D)
  refine ⟨by rw [viajero,←l];exact p,not_iff_not.mp ?_⟩
  exact ⟨fun a=>pasa a u.symm,fun a=>pasa a u⟩

theorem movido (l : i≤j) (w n : ℕ) :
    iterar i (copia w j n) = iterar i w + 3^peso i w*(2^(j-i)*(B*n)) := by
  rw [copia,←Nat.add_sub_of_le l,pow_add,mul_assoc, (alzar _ _ _).1]
  rw [Nat.add_sub_cancel_left]

theorem conduce (p : sigue (visto 44) w j) (n : ℕ) :
    sigue (visto 44) (copia w j n) j := by
  intro i h
  apply paso _ |>.mp (p i h)
  rw [movido h.le,Nat.modEq_iff_dvd' (by omega),Nat.add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _

theorem destino (w j n : ℕ) :
    iterar j (copia w j n) = iterar j w + 3^peso j w*(B*n) :=
  (alzar _ _ _).1

end CodexBCopiaHastaElDestino
#print axioms CodexBCopiaHastaElDestino.paso
#print axioms CodexBCopiaHastaElDestino.mantiene
#print axioms CodexBCopiaHastaElDestino.conduce
#print axioms CodexBCopiaHastaElDestino.destino
