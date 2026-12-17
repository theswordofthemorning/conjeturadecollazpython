/- El parámetro final fuerza k+16 bajadas D. Se controla tanto
   el tamaño como el primer momento en que el código puede bajar. -/
import BloquesCodigo
namespace SalidaBloques
open Salidas TerminalesHuella VecinasPrefijo IndiceTerminal InduccionImpares
open PrimerCodigo BloquesCodigo FuenteTerminal RelojFuente
variable {t k w r u v b p H : Nat}

theorem cadena (k : Nat) (g : 0<b) : Ruta (4^k*b+1) (3^k*b+1) := by
  induction k generalizing b with
  | zero => simp only [Nat.pow_zero]; exact mismo _
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ 3,Nat.mul_assoc (3^k)]
    have a : 0<4^k*b := Nat.mul_pos (Nat.pow_pos (by decide)) g
    refine unir (uno (b:=4^k*(3*b)+1) (Or.inr (Or.inl ⟨by omega,by omega,?_⟩))) (ih (by omega))
    rw [Nat.mul_left_comm (4^k) 3]
    omega

theorem pequeno (h : 4^(k+16)*b≤18*(9^k*t)) : 18*(3^(k+16)*b)≤4*(8^k*t) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<4^(k+16) from Nat.pow_pos (by decide))
  calc
    _ = (18*3^(k+16))*(4^(k+16)*b) := by ac_rfl
    _ ≤ (18*3^(k+16))*(18*(9^k*t)) := Nat.mul_le_mul_left _ h
    _ = (324*3^16)*((3*9)^k*t) := by
      rw [Nat.pow_add 3,Nat.mul_pow,show 324=18*18 by decide]; ac_rfl
    _ ≤ (4*4^16)*((4*8)^k*t) := Nat.mul_le_mul (by decide)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) k))
    _ = _ := by rw [Nat.pow_add 4,Nat.mul_pow]; ac_rfl

theorem conseguir (g : 0<t) (q : 4*(8^k*t)+18<27*w)
    (a : 3^(2*k+1)*t=4^(k+16)*u+1) :
    ∃ s l, Hoja (nodo (9^k*t)) s ∧ Indice s l ∧ codigo l<w := by
  have o : 0<9^k*t := Nat.mul_pos (Nat.pow_pos (by decide)) g
  rw [Nat.pow_succ',Nat.pow_mul,show 3^2=9 by decide,Nat.mul_assoc] at a
  have b : 0<6*u := by
    by_cases y : u=0
    · rw [y,Nat.mul_zero] at a
      omega
    omega
  have y : 4^(k+16)*(6*u)=18*(9^k*t)-6 := by
    rw [Nat.mul_left_comm (4^(k+16)) 6]
    omega
  have m := pequeno (t:=t) (k:=k) (b:=6*u) (by omega)
  have l : Baja (nodo (9^k*t)) (4^(k+16)*(6*u)+1) := by
    unfold nodo
    exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  obtain ⟨s,f⟩ := hay (show 0<3^(k+16)*(6*u)+1 by omega)
  have j := cota (by omega) (Classical.choose_spec f.1)
  have r := RelojFuente.limite (by omega) f.1
  obtain ⟨i,e⟩ := IndiceTerminal.existe j.1 f.2
  refine ⟨s,i,⟨unir (uno l) (unir (cadena (k+16) b) f.1),f.2⟩,e,?_⟩
  have := e.2.2
  unfold codigo
  split <;> omega
end SalidaBloques
#print axioms SalidaBloques.cadena
#print axioms SalidaBloques.pequeno
#print axioms SalidaBloques.conseguir
