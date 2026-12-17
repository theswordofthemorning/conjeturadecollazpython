/- Regreso desde un blanco común. Se puede acortar el plazo
   a costa de aumentar el nivel de destino por una potencia de dos. -/
import AlturaMarcas
namespace RegresoMarcas
open Salidas PalabrasExcursion
variable {X M Y z a j k w r : Nat}

def Regreso (z Y k : Nat) := ∃ i, i≤k ∧ iterar i z≤Y

def Cruce (z a Y k : Nat) := ∃ i, i≤k ∧ 3^(cuenta i z)*a≤2^i*Y

theorem necesario (p : Regreso z Y k) (b : a≤z) : Cruce z a Y k := by
  obtain ⟨i,g,u⟩ := p
  exact ⟨i,g,Nat.le_trans (Nat.mul_le_mul_left _ b)
    (Nat.le_trans (CapasPrefijos.multiplicador i z) (Nat.mul_le_mul_left _ u))⟩

theorem suficiente (p : Cruce z a Y k) (b : z+2^k≤a) : Regreso z Y k := by
  obtain ⟨i,g,u⟩ := p
  have s := Nat.le_trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0<2) g) z) b
  refine ⟨i,g,Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n:=i) (by decide : 0<2))⟩
  exact Nat.le_trans (Nat.le_of_lt (RetornoExcursion.final i z))
    (Nat.le_trans (Nat.mul_le_mul_left _ s) u)

theorem acortar (p : Regreso z Y (k+w)) : Regreso z (2^w*Y) k := by
  obtain ⟨i,g,u⟩ := p
  let m := min i k
  obtain ⟨l,e⟩ := Nat.exists_eq_add_of_le (show m≤i by unfold m; omega)
  have a := CapasPrefijos.multiplicador l (iterar m z)
  rw [← sumar,← e] at a
  refine ⟨m,by unfold m; omega,?_⟩
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    (Nat.le_trans a (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by unfold m at e; omega)) u))

theorem periodo (p : 2*(X*3^r)≤3*(a*2^j)) (h : 2^(j+k+w)≤X) :
    2*2^w*(2^k*3^(r+3))≤81*a := by
  rw [Nat.add_assoc] at h
  have u := VentanaMarcas.modulo p h
  rw [Nat.pow_add] at u
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) u

end RegresoMarcas
#print axioms RegresoMarcas.necesario
#print axioms RegresoMarcas.suficiente
#print axioms RegresoMarcas.acortar
#print axioms RegresoMarcas.periodo
