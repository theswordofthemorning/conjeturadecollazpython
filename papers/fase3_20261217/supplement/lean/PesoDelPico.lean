/- Franja de pesos en una primera caída y restricción necesaria
   sobre el peso de un prefijo que alcanza una altura dada. -/
import TrasladoSufijo
namespace PesoDelPico
open Salidas PalabrasExcursion DosParesFinales DemoraDiadica
variable {h x i n Y M : Nat}

theorem gradual (x i : Nat) :
    2^(cuenta i x)*(iterar i x+1)≤3^(cuenta i x)*(x+1) := by
  induction i generalizing x with
  | zero => simp [cuenta,iterar]
  | succ i ih =>
    have v : 2^(x%2)*(T x+1)≤3^(x%2)*(x+1) := by
      by_cases e : x%2=0
      · rw [e]; unfold T; split <;> omega
      rw [show x%2=1 by omega]; unfold T; split <;> omega
    rw [cuenta,iterar,Nat.pow_add,Nat.pow_add 3]
    calc
      _ = 2^(x%2)*(2^(cuenta i (T x))*(iterar i (T x)+1)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (ih (T x))
      _ = 3^(cuenta i (T x))*(2^(x%2)*(T x+1)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ v
      _ = _ := by ac_rfl

theorem franja (a : Tarda h x) (g : 2*h<x) :
    2^h*iterar h x≤3^(cuenta h x)*(x+2*h) ∧ 2^h<2*3^(cuenta h x) := by
  induction h with
  | zero => simp [cuenta,iterar]
  | succ h ih =>
    obtain ⟨b,c⟩ := ih (fun i w => a i (by omega)) (by omega)
    have r : 2^(h+1)*iterar (h+1) x≤3^(cuenta (h+1) x)*(x+2*(h+1)) := by
      rw [BalanceImpares.anadir,Nat.pow_add 3,Nat.pow_succ,Nat.mul_assoc (2^h),sumar h 1]
      change 2^h*(2*T (iterar h x)) ≤ _
      by_cases e : iterar h x%2=0
      · have v : 2*T (iterar h x)=iterar h x := by unfold T; split <;> omega
        rw [e,v,Nat.pow_zero,Nat.mul_one]
        exact Nat.le_trans b (Nat.mul_le_mul_left _ (by omega))
      have v : 2*T (iterar h x)=3*iterar h x+1 := by unfold T; split <;> omega
      rw [show iterar h x%2=1 by omega,v,Nat.pow_one,Nat.mul_add,Nat.mul_one,
        Nat.mul_left_comm _ 3,Nat.mul_comm _ 3,Nat.mul_assoc 3 (3^_),
        show x+2*(h+1)=x+2*h+2 by omega,Nat.mul_add (3^_),Nat.mul_add 3]
      apply Nat.add_le_add (Nat.mul_le_mul_left 3 b)
      rw [Nat.mul_comm _ 2]
      exact Nat.le_trans (Nat.le_of_lt c) (Nat.le_mul_of_pos_left _ (by decide))
    refine ⟨r,Nat.lt_of_mul_lt_mul_right (a:=x) ?_⟩
    calc
      _ ≤ _ := Nat.mul_le_mul_left _ (a (h+1) (by omega))
      _ ≤ _ := r
      _ < 3^(cuenta (h+1) x)*(2*x) := Nat.mul_lt_mul_of_pos_left (by omega)
        (Nat.pow_pos (by decide))
      _ = _ := by ac_rfl

theorem total (u : Primera x n) (b : n≤h+2) (t : i≤n) :
    3^(cuenta i x)<4*2^h := by
  have w := Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_le_of_lt (CapasPrefijos.multiplicador n x)
      (Nat.mul_lt_mul_of_pos_left u.1 (Nat.pow_pos (by decide : 0<2))))
  have y : cuenta i x≤cuenta n x := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le t
    rw [ContraccionParidades.suma]; omega
  have r := Nat.pow_le_pow_right (by decide : 0<2) b
  rw [Nat.pow_add,Nat.mul_comm] at r
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) y) (Nat.lt_of_lt_of_le w r)

theorem separar (u : x≤M) (g : 2^h≤M) (t : i≤h) (r : Y≤iterar i x) :
    2^i*Y<3^(cuenta i x)*(2*M) := by
  have d := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) t) g
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ r) (Nat.lt_of_lt_of_le
    (RetornoExcursion.final i x) (Nat.mul_le_mul_left _ (by omega)))

end PesoDelPico
#print axioms PesoDelPico.gradual
#print axioms PesoDelPico.franja
#print axioms PesoDelPico.total
#print axioms PesoDelPico.separar
