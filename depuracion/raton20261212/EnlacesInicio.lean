/- En cada fila, una progresión del mayor y una del menor. -/
import MapaFamilias

namespace EnlacesInicio
open Salidas TresUnos MapaFamilias

def Enlace (r i j k l h d : Nat) : Prop :=
  i ≤ 6 ∧ j ≤ 17 ∧ 0 < h ∧ 0 < d ∧
  ∀ t, l+d*t < k+h*t ∧
    iterar i (familia r (k+h*t)) = iterar j (familia r (l+d*t))

theorem testigo {r i j k l h d x y : Nat}
    (ha : i ≤ 6 ∧ j ≤ 17 ∧ 0 < d ∧ d < h ∧ l < k)
    (hb : iterar i (familia r k) = iterar j (familia r l))
    (hc : 96*h = 2^i*x) (hd : 96*d = 2^j*y)
    (he : 3^(peso i (familia r k))*x = 3^(peso j (familia r l))*y) :
    Enlace r i j k l h d := by
  obtain ⟨hi,hj,hpos,hlt,hl⟩ := ha
  refine ⟨hi,hj,by omega,hpos,?_⟩
  intro t
  have h1 : familia r (k+h*t) = familia r k + 2^i*(x*t) := by
    unfold familia
    rw [Nat.mul_add, ← Nat.mul_assoc 96, hc, Nat.mul_assoc, Nat.add_assoc]
  have h2 : familia r (l+d*t) = familia r l + 2^j*(y*t) := by
    unfold familia
    rw [Nat.mul_add, ← Nat.mul_assoc 96, hd, Nat.mul_assoc, Nat.add_assoc]
  constructor
  · have := Nat.mul_le_mul_right t (show d ≤ h by omega)
    omega
  rw [h1,h2,trasladar,trasladar,hb, ← Nat.mul_assoc, he, Nat.mul_assoc]

end EnlacesInicio
#print axioms EnlacesInicio.testigo
