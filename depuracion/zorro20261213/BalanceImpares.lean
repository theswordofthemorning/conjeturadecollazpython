/- El producto de los errores se paga una sola vez por el conjunto
   de valores distintos. Después se suman las ventanas de h entradas. -/
import ProductoOrbita
namespace BalanceImpares
open Salidas PalabrasExcursion LongitudAcotada ProductoOrbita TiempoTecho
variable {n x N h q : Nat}

theorem anadir (h x : Nat) : cuenta (h+1) x=cuenta h x+iterar h x%2 := by
  rw [ContraccionParidades.suma h 1,cuenta,cuenta,Nat.zero_add]

theorem producto (x n : Nat) :
    2^n*iterar n x*prod (fun i => iterar i x) n ≤
      3^(cuenta n x)*x*prod (fun i => iterar i x+1) n := by
  induction n with
  | zero => simp [prod,cuenta,iterar]
  | succ n ih =>
    have u : 2*T (iterar n x) ≤ 3^(iterar n x%2)*(iterar n x+1) := by
      by_cases g : iterar n x%2=0
      · rw [g]; unfold T; split <;> omega
      rw [show iterar n x%2=1 by omega]; unfold T; split <;> omega
    rw [prod,prod,Nat.pow_succ,anadir,Nat.pow_add,sumar n 1]
    calc
      _ = 2^n*iterar n x*prod (fun i => iterar i x) n*(2*T (iterar n x)) := by
        change 2^n*2*T (iterar n x)*_ = _
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul ih u
      _ = _ := by ac_rfl

theorem razon (g : 0<x) (b : x<N) (p : ∀ i, i<n → iterar i x<N)
    (d : Distintos x n) : 2^n≤3^(cuenta n x)*N^2 := by
  have a (i : Nat) := TerminalesHuella.positivo g i
  have h (m : Nat) : 0<prod (fun i => iterar i x) m := by
    induction m with
    | zero => exact Nat.zero_lt_one
    | succ m ih => rw [prod]; exact Nat.mul_pos ih (a _)
  have u := telescopio (f:=fun i => iterar i x) (fun i _ => a i) d (by omega) p
  apply Nat.le_of_mul_le_mul_right _ (h n)
  calc
    _ ≤ 2^n*iterar n x*prod (fun i => iterar i x) n := Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ (a _))
    _ ≤ _ := producto x n
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_of_lt b)) u
    _ = _ := by rw [Nat.pow_two]; ac_rfl

theorem peso (g : 0<x) (b : x<2^h) (p : ∀ i, i<n → iterar i x<2^h)
    (d : Distintos x n) (s : 3^q≤2^h) : q*n≤h*cuenta n x+2*h*h := by
  have a := Nat.pow_le_pow_left (razon g b p d) h
  have t := Nat.pow_le_pow_left s n
  rw [← Nat.pow_mul,← Nat.pow_mul 2,Nat.mul_comm h n,Nat.pow_mul 2] at t
  have w : 3^(q*n)≤3^(h*cuenta n x+2*h*h) := by
    apply Nat.le_trans (Nat.le_trans t a)
    rw [Nat.mul_pow,Nat.pow_add,Nat.mul_comm h (cuenta n x),Nat.pow_mul 3 (cuenta n x),
      ← Nat.pow_mul 2,← Nat.pow_mul 2,Nat.mul_comm h 2]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  apply Nat.le_of_not_lt
  intro r
  have := Nat.pow_le_pow_right (by decide : 0<3)
    (show h*cuenta n x+2*h*h+1≤q*n by omega)
  rw [Nat.pow_succ] at this
  have := Nat.pow_pos (n:=h*cuenta n x+2*h*h) (by decide : 0<3)
  omega

theorem paridades (n x : Nat) : suma (fun i => iterar i x%2) n=cuenta n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [suma,ih,anadir]

theorem desplazar (h n x : Nat) : cuenta n x≤h+cuenta n (iterar h x) := by
  have t : cuenta h x≤h := by
    induction h with
    | zero => exact Nat.le_refl _
    | succ h ih => rw [anadir]; omega
  have e := ContraccionParidades.suma h n x
  rw [Nat.add_comm h n,ContraccionParidades.suma n h] at e
  omega

theorem ventanas (n x h : Nat) : h*cuenta n x ≤
    suma (fun i => cuenta h (iterar i x)) n+h*h := by
  induction h with
  | zero => simp [cuenta,SumaParidades.constante]
  | succ h ih =>
    have v (i : Nat) : cuenta (h+1) (iterar i x)=
        cuenta h (iterar i x)+iterar i (iterar h x)%2 := by
      rw [anadir,← sumar,← sumar,Nat.add_comm i h]
    simp only [v]
    rw [SumaParidades.adicion,paridades,Nat.succ_mul,Nat.succ_mul,Nat.mul_succ]
    have := desplazar h n x
    omega

end BalanceImpares
#print axioms BalanceImpares.razon
#print axioms BalanceImpares.peso
#print axioms BalanceImpares.ventanas
