/- Al pedir el mismo fenómeno en toda una progresión se acotan las
   pendientes de los dos caminos, incluidos todos sus prefijos. -/
import RecorteVisitante
namespace RamaImpar.Extremos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 5000000
attribute [local irreducible] iterar peso T

theorem pesoMenor {n m H i : Nat} (v : Serie n m H) (p : 0<i) (l : i≤H+3) :
    9*2^i≤8*3^peso i m := by
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le l
  have u := e.symm
  apply Nat.le_of_not_gt
  intro a
  let t := iterar i m+1
  have b : 2^j*3^peso i m<9*2^H := by
    have d := Nat.mul_lt_mul_of_pos_left a (Nat.two_pow_pos H)
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    rw [←Nat.mul_assoc,←Nat.pow_add,←e,Nat.pow_add 2 H 3,Nat.mul_assoc,
        show 2^i*(9*2^H)=2^H*(9*2^i) by ac_rfl]
    exact d
  have k := v t
  have z : m+2^(H+3)*t=m+2^i*(2^j*t) := by rw [e,Nat.pow_add,Nat.mul_assoc]
  have w : peso i (m+2^(H+3)*t)=peso i m := by rw [z,(alzar _ _ _).2]
  have r := recorte k u p (by rw [w]; exact Nat.le_of_lt b)
  rw [z,(alzar _ _ _).1,←Nat.mul_assoc (3^_),Nat.mul_comm (3^_) (2^j)] at r
  have c := Nat.mul_le_mul_right t (show 2^j*3^peso i m+1≤9*2^H by omega)
  rw [Nat.add_mul,Nat.one_mul] at c
  unfold t at *
  omega

theorem pesoOrigen {n m H i : Nat} (v : Serie n m H) (l : i≤H) :
    2^i≤3^peso i n := by
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le l
  let t := iterar i n+1
  have b := origenEnPie (v t) l
  have z : n+9*2^H*t=n+2^i*(9*2^j*t) := by rw [e,Nat.pow_add]; ac_rfl
  rw [z,(alzar _ _ _).1] at b
  apply Nat.le_of_not_gt
  intro a
  have u : t≤9*2^j*t := Nat.le_mul_of_pos_left t (by have := Nat.two_pow_pos j; omega)
  have c := Nat.mul_le_mul_right (9*2^j*t) (show 3^peso i n+1≤2^i by omega)
  rw [Nat.add_mul,Nat.one_mul] at c
  unfold t at *
  omega

theorem despues {n m H : Nat} (v : Serie n m H) (K : Nat) :
    ∃ i, i<2^K ∧ ∀ z,
      let t := i+2^K*z
      let N := n+9*2^H*t
      let M := m+2^(H+3)*t
      Forzada N M H ∧ (∀ j, j≤H+K → N≤iterar j N) ∧
        (∀ j, j≤H+3+K → M≤iterar j M) := by
  obtain ⟨i,b,u⟩ := elegirCifra (iterar H n+1) 0 (3^(peso H n+2)) K (imparTres _)
  refine ⟨i,b,?_⟩
  intro z t N M
  have w : Forzada N M H := v t
  have d : 2^K∣iterar H N+1 := by
    unfold N t
    rw [(alzarNueve H n _).1,Nat.add_right_comm]
    exact Nat.dvd_of_mod_eq_zero (by rw [u,Nat.zero_mod])
  refine ⟨w,?_,?_⟩
  · intro j l
    by_cases h : j≤H
    · exact origenEnPie w h
    rw [show j=H+(j-H) by omega,Salidas.sumar]
    exact Nat.le_trans (origenEnPie w (Nat.le_refl _)) (noBajaRacha d (by omega))
  · intro j l
    by_cases h : j≤H+3
    · exact menorEnPie w h
    rw [show j=H+3+(j-(H+3)) by omega,Salidas.sumar]
    rw [←w.2.2.2.2.1.1] at d
    exact Nat.le_trans (menorEnPie w (Nat.le_refl _)) (noBajaRacha d (by omega))

#print axioms pesoMenor
#print axioms pesoOrigen
#print axioms despues
end RamaImpar.Extremos
