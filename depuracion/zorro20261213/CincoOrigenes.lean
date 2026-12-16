/- Inversión de T en familias afines con parámetro t≥0.
   En el verificador, A=0 exige que no exista origen admisible. -/
import NueveOrigenes
namespace CincoOrigenes
open Salidas RaicesGrafo TresUnos

def aqui (A B r s : Nat) : Bool :=
  decide (s%81=0 ∧ (r%9=2 → 0<A ∧ A≤r ∧ B≤s) ∧
    (r%81=20 → 0<A ∧ 9*A+2≤r ∧ 9*B≤s))

def revisar (A B : Nat) : Nat → Nat → Nat → Bool
  | 0,r,s => aqui A B r s
  | n+1,r,s => aqui A B r s && revisar A B n (2*r) (2*s) &&
      (r%3 != 2 || revisar A B n ((2*r-1)/3) (2*s/3))

theorem frente {l a t r s A B : Nat} (p : Lado l a) (c : aqui A B r s=true)
    (e : a=r+s*t) : 0<A ∧ A+B*t≤9*l+2 := by
  simp only [aqui,decide_eq_true_eq] at c
  obtain ⟨u,q,v⟩ := c
  obtain ⟨d,rfl⟩ := Nat.dvd_of_mod_eq_zero u
  rw [Nat.mul_assoc] at e
  rcases p with h|h
  · obtain ⟨f,g,h⟩ := q (by omega)
    have := Nat.mul_le_mul_right t h
    rw [Nat.mul_assoc] at this
    omega
  obtain ⟨f,g,h⟩ := v (by omega)
  have := Nat.mul_le_mul_right t h
  rw [Nat.mul_assoc,Nat.mul_assoc] at this
  omega

theorem valida {l a t r s A B n j : Nat} (p : Lado l a)
    (c : revisar A B n r s=true) (u : j≤n) (e : iterar j a=r+s*t) :
    0<A ∧ A+B*t≤9*l+2 := by
  induction n generalizing j r s with
  | zero =>
    rw [show j=0 by omega,iterar] at e
    exact frente p c e
  | succ n ih =>
    simp only [revisar,Bool.and_eq_true] at c
    cases j with
    | zero => exact frente p c.1.1 e
    | succ j =>
      rw [sumar] at e
      change T (iterar j a)=_ at e
      unfold T at e
      split at e
      · apply ih c.1.2 (by omega : j≤n)
        rw [Nat.mul_assoc]
        omega
      have w := c.1.1
      simp only [aqui,decide_eq_true_eq] at w
      obtain ⟨d,rfl⟩ := Nat.dvd_of_mod_eq_zero w.1
      rw [Nat.mul_assoc] at e
      have g : r%3=2 := by omega
      have k := c.2
      simp only [g,bne_self_eq_false,Bool.false_or] at k
      apply ih k (by omega : j≤n)
      rw [show 2*(81*d)/3=54*d by omega,Nat.mul_assoc]
      omega

def objetivo (t : Nat) := 265720+531441*t
def base (n : Nat) := 16*(2^n*3^(12-n)-1)
def escala (n : Nat) := 32*2^n*3^(12-n)
def precio (n t : Nat) := base n+escala n*t

theorem cuatro {l a t j : Nat} (p : Lado l a) (h : j≤4) (e : iterar j a=objetivo t) : False := by
  have c : revisar 0 0 4 265720 531441=true := by decide +kernel
  exact (Nat.lt_irrefl 0) (valida p c h e).1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem minimo {l a t n j : Nat} (p : Lado l a) (u : n≤4) (h : j≤5+n)
    (e : iterar j a=objetivo t) : precio n t≤9*l+2 := by
  have c : revisar (base n) (escala n) (5+n) 265720 531441=true := by
    rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  exact (valida p c h e).2

theorem exacto {n : Nat} (u : n≤4) (t : Nat) :
    (objetivo t)%3≠0 ∧ precio n t%9=2 ∧ iterar (5+n) (precio n t)=objetivo t ∧
    3^n*(precio n t+16)=16*2^n*(2*objetivo t+1) := by
  have c : precio n t=base n+2^(5+n)*(3^(12-n)*t) := by
    unfold precio escala
    rw [Nat.pow_add,← Nat.mul_assoc]
  rw [c,trasladar]
  have b : iterar (5+n) (base n)=265720 ∧ peso (5+n) (base n)=n := by
    rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  rw [b.1,b.2]
  unfold base objetivo
  rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> omega

#print axioms valida
#print axioms cuatro
#print axioms minimo
#print axioms exacto
end CincoOrigenes
