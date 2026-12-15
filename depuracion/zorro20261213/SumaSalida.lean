/- Tras la salida, el primer par ya exige una unidad de corrección.
   Para una nueva llegada por el vecino inferior se necesitan tres. -/
import EncuentroVecino
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T

def sumaSalida (h x : Nat) := 2^h*(iterar h x+1)-3^(peso h x)*(x+1)

theorem datosSuma (h x : Nat) :
    2^h*(iterar h x+1)=3^(peso h x)*(x+1)+sumaSalida h x := by
  unfold sumaSalida
  have := (errorAumentado h x).1
  omega

theorem primeraPar {x h : Nat} (a : x%2=0) (b : 0<h) :
    3^(peso h x)≤sumaSalida h x ∧ 2^h≤2*sumaSalida h x ∧
    3*sumaSalida h x≤3^h := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h≠0 by omega)
  rw [Nat.succ_eq_add_one] at *
  have e : 2*T x=x := by unfold T; rw [if_pos a]; omega
  have t : peso (i+1) x=peso i (T x) := by rw [peso,a]; omega
  have d := datosSuma (i+1) x
  rw [iterar,t,Nat.pow_succ'] at d
  have c := (errorAumentado i (T x)).1
  have u := Nat.mul_le_mul_left 2 c
  rw [←Nat.mul_assoc 2 (2^i), Nat.mul_left_comm 2 (3^_),Nat.mul_add 2,e,
      show x+2*1=x+1+1 by omega,Nat.mul_add _ (x+1)] at u
  refine ⟨by rw [t]; omega,?_,?_⟩
  · clear t d c b u
    induction i with
    | zero =>
      change 2^1≤2*sumaSalida 1 x
      have f := datosSuma 1 x
      rw [iterar,iterar,peso,peso,a] at f
      omega
    | succ i ih =>
      have p := datosSuma (i+1) x
      have q := datosSuma (i+1+1) x
      rw [(ultimo (i+1) x).1,(ultimo (i+1) x).2,Nat.pow_add 3,Nat.pow_succ 2 (i+1),
          Nat.mul_assoc] at q
      rcases marcha (iterar (i+1) x) with ⟨l,r⟩|⟨l,r⟩
      · rw [l,Nat.pow_zero,Nat.mul_one,show 2*(T (iterar (i+1) x)+1)=iterar (i+1) x+1+1 by omega,
            Nat.mul_add _ (iterar _ _+1)] at q
        rw [Nat.pow_succ 2 (i+1)]
        omega
      · rw [l,Nat.pow_one,show 2*(T (iterar (i+1) x)+1)=3*(iterar (i+1) x+1) by omega,
            Nat.mul_left_comm _ 3,Nat.mul_comm _ 3,Nat.mul_assoc] at q
        rw [Nat.pow_succ 2 (i+1)]
        omega
  · have v := (errorPares (i+1) x).1
    have g := datosSuma (i+1) x
    have j := cantidad i (T x)
    let k := i-peso (i+1) x
    have l : i=peso (i+1) x+k := by unfold k; omega
    have o : 2^(k+1)≤3^k+1 := by
      clear l
      generalize k = z
      induction z with
      | zero => decide
      | succ z ih =>
        have := Nat.pow_pos (n:=z) (by decide : 0<3)
        rw [Nat.pow_succ 2 (z+1),Nat.pow_succ 3]
        omega
    have m := Nat.mul_le_mul_left (3^(peso (i+1) x)) o
    rw [Nat.mul_add _ (3^k),←Nat.pow_add,←l] at m
    rw [show i+1-peso (i+1) x=k+1 by omega,Nat.mul_add _ x] at v
    rw [Nat.mul_add _ x] at g
    rw [Nat.pow_succ]
    omega

#print axioms primeraPar
end RamaImpar
