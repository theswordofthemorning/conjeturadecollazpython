/- Reducción del umbral de bloques. Contabilidad exacta de los pares
   del visitante y del gasto de pendiente al retirar un paso. -/
import CosteBloque
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3100000
attribute [local irreducible] iterar peso T

def CuentaBloque (j m w e : Nat) : Prop :=
  j≤peso j m+e ∧ 2^j*3^w≤2^(w+e)*3^(peso j m)

theorem cotaCuenta {j m w e c d : Nat} (q : CuentaBloque j m w e)
    (l : c≤w) (fd : FueraBloque d) (hz : 3^c ∣ 11*(iterar j m+1)+d) :
    11*3^c≤2^c*3^e*d := by
  obtain ⟨a,b⟩ := q
  by_cases v : c≤peso j m
  · exact Nat.le_trans (desvioBloque fd v hz)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (show j-peso j m≤e by omega))))
  have i : peso j m≤c := by omega
  have p : 2^j*3^(w+2-peso j m)≤9*2^(w+e) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=peso j m) (by decide : 0<3))
    rw [Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel (by omega : peso j m≤w+2),
        Nat.pow_add 3 w 2,show (3:Nat)^2=9 by decide,←Nat.mul_assoc,
        Nat.mul_comm _ 9,Nat.mul_assoc 9]
    exact Nat.mul_le_mul_left _ b
  have f := desvioBloque fd (Nat.le_refl _) (Nat.dvd_trans (Nat.pow_dvd_pow 3 i) hz)
  have g := margenBloque (cantidad j m) i l (Nat.le_refl _) p
  have x := Nat.mul_le_mul_right (3^(c-peso j m)) f
  have y := Nat.mul_le_mul_left (2^peso j m*d) g
  have s := Nat.le_trans x (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) y)
  rw [Nat.mul_assoc 11,←Nat.pow_add,Nat.add_sub_of_le i] at s
  apply Nat.le_trans s
  conv => rhs; lhs; lhs; rw [←Nat.add_sub_of_le i,Nat.pow_add]
  exact Nat.le_of_eq (by ac_rfl)

theorem cuentaPar {j m w e : Nat} (q : CuentaBloque (j+1) m w e)
    (p : iterar j m%2=0) : 0<e ∧ CuentaBloque j m w (e-1) := by
  obtain ⟨a,b⟩ := q
  rw [(ultimo j _).2,p,Nat.add_zero (peso j m)] at a b
  have := cantidad j m
  refine ⟨by omega,by omega,?_⟩
  rw [show w+e=w+(e-1)+1 by omega,Nat.pow_succ',Nat.pow_succ' (n:=w+(e-1)),
      Nat.mul_assoc,Nat.mul_assoc 2 (2^(w+(e-1)))] at b
  omega

theorem cuentaImpar {j m w e : Nat} (q : CuentaBloque (j+1) m (w+1) e)
    (p : iterar j m%2=1) : CuentaBloque j m w e := by
  obtain ⟨a,b⟩ := q
  rw [(ultimo j _).2,p] at a b
  refine ⟨by omega,?_⟩
  rw [show w+1+e=w+e+1 by omega,Nat.pow_succ 2 j,Nat.pow_succ 3 w,
      Nat.pow_succ 2 (w+e),Nat.pow_succ 3 (peso j m),
      Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm (2^(w+e))] at b
  omega

theorem ceroCuenta {j m w e : Nat} (q : CuentaBloque j m w e)
    (p : 2^(w+e)<3^w) : 0<peso j m := by
  apply Nat.lt_of_not_ge
  intro a
  have b := q.2
  rw [show peso j m=0 by omega,Nat.pow_zero,Nat.mul_one] at b
  exact Nat.not_le_of_gt p (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) b)

theorem sinTres {j m : Nat} (a : 0<peso j m) : iterar j m%3≠0 := by
  induction j with
  | zero => simp [peso] at a
  | succ j ih =>
    rw [(ultimo j _).2] at a
    rw [(ultimo j _).1]
    rcases marcha (iterar j m) with ⟨l,e⟩|⟨l,e⟩
    · have := ih (by omega)
      omega
    · omega

#print axioms cotaCuenta
#print axioms cuentaPar
#print axioms cuentaImpar
#print axioms sinTres
end RamaImpar
