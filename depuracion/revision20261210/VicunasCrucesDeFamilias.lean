import VicunasMenores
import Mathlib.Tactic.Ring

namespace VicunasCrucesDeFamilias
open VicunasMenores

/-- Las dos composiciones difieren por la traslación c, con c=1/3 en la aplicación. -/
theorem traslacion_modular {R : Type*} [CommRing R] (x c : R) :
    (2*(2*x)-1)*c - 2*((2*x-1)*c) = c := by ring

theorem tres_pasos (n : ℕ) : I 3 (3+8*n) = 4+9*n := by
  have p : T (3+8*n) = 5+12*n := by unfold T; split <;> omega
  have q : T (5+12*n) = 8+18*n := by unfold T; split <;> omega
  have s : T (8+18*n) = 4+9*n := by unfold T; split <;> omega
  simp [I, p, q, s]

/-- Dos progresiones de orígenes menores coinciden en toda una familia de sitios. -/
theorem encuentro_en_643 (t : ℕ) :
    I 3 (507+768*t) = 571+864*t ∧ I 3 (571+864*t) = 643+972*t ∧
    507+768*t < 571+864*t ∧ 571+864*t < 643+972*t := by
  constructor
  · have p : 507+768*t = 3+8*(63+96*t) := by ring
    rw [p, tres_pasos]
    ring
  constructor
  · have p : 571+864*t = 3+8*(71+108*t) := by ring
    rw [p, tres_pasos]
    ring
  constructor <;> omega

end VicunasCrucesDeFamilias

#print axioms VicunasCrucesDeFamilias.traslacion_modular
#print axioms VicunasCrucesDeFamilias.tres_pasos
#print axioms VicunasCrucesDeFamilias.encuentro_en_643
