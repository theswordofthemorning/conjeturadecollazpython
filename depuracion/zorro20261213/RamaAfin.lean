/- La igualdad afín en todos los parámetros fuerza por sí misma la cota
   de peso y el presupuesto. No se presupone paridad fija del visitante. -/
import RamaFamilias
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 1200000
attribute [local irreducible] iterar peso T

theorem pendiente {h b B r : Nat} (orden : ∀ t, b+B*t < r+9*2^h*t) :
    B ≤ 9*2^h := by
  apply Classical.byContradiction
  intro no
  have c := Nat.mul_le_mul_right r (show 9*2^h+1≤B by omega)
  rw [Nat.add_mul,Nat.one_mul] at c
  have := orden r
  omega

theorem presupuestoAfin {j h b B p y : Nat} (c : B ≤ 9*2^h)
    (a : ∀ t, iterar j (b+B*t)=y+3^p*t) (t : Nat) :
    Alcanza h p (y+3^p*t) (b+B*t) j := by
  have eq := a (t+2^j)
  rw [Nat.mul_add,← Nat.add_assoc,Nat.mul_comm B (2^j), (alzar j _ B).1,
      a t, Nat.mul_add (3^p), ←Nat.add_assoc] at eq
  have u := Nat.add_left_cancel eq
  let w := peso j (b+B*t)
  have d : 3^w ∣ 3^p * 2^j := ⟨B,u.symm⟩
  have x : Nat.Coprime (3^w) (2^j) :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  have l := Nat.le_of_dvd (by exact Nat.pow_pos (by decide)) (x.dvd_of_dvd_mul_right d)
  have wp : w ≤ p := by
    apply Classical.byContradiction
    intro no
    have := Nat.pow_lt_pow_right (by decide : 1<3) (show p<w by omega)
    omega
  refine ⟨a t,wp,?_⟩
  have e : B=2^j*3^(p-w) := by
    apply Nat.eq_of_mul_eq_mul_left (by exact Nat.pow_pos (by decide : 0<3) (n:=w))
    rw [show 3^w*B=3^p*2^j from u,← Nat.mul_assoc, Nat.mul_comm (3^w), Nat.mul_assoc,
        ← Nat.pow_add, Nat.add_sub_of_le wp, Nat.mul_comm]
  rw [← e]
  exact c

theorem sinCentro {r b B h : Nat}
    (base : Cerrada r h (peso h r+2) (iterar h r))
    (orden : ∀ t, b+B*t < r+9*2^h*t)
    (j : Nat) (a : ∀ t, iterar j (b+B*t)=iterar h (r+9*2^h*t)) : False := by
  have u := presupuestoAfin (p:=peso h r+2) (y:=iterar h r) (j:=j) (b:=b)
    (pendiente orden) (fun t => (a t).trans (alzarNueve h r t).1) 0
  simp only [Nat.mul_zero,Nat.add_zero] at u
  have eq := (base.1 _ _ u).1
  have := orden 0
  omega

theorem sinDerecha {r b B h : Nat}
    (base : Cerrada r h (peso h r+2) (iterar h r))
    (orden : ∀ t, b+B*t < r+9*2^h*t)
    (j : Nat) (a : ∀ t, iterar j (b+B*t)=3*iterar h (r+9*2^h*t)+2) : False := by
  have u := presupuestoAfin (p:=peso h r+2+1) (y:=3*iterar h r+2) (j:=j) (b:=b)
    (pendiente orden) (fun t => by
      rw [a t, (alzarNueve h r t).1, Nat.pow_succ' (m:=3) (n:=peso h r+2),
          Nat.mul_assoc 3 (3^(peso h r+2)),Nat.mul_add]
      omega) 0
  simp only [Nat.mul_zero,Nat.add_zero] at u
  exact base.2 _ _ u

#print axioms pendiente
#print axioms presupuestoAfin
#print axioms sinCentro
#print axioms sinDerecha
end RamaImpar
