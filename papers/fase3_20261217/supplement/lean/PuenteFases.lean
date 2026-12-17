/-
  Puente entre las salidas y la familia 20 módulo 27.
  Compilación aislada desde esta carpeta (no requiere Mathlib):
  dir=$(mktemp -d)
  lean -o "$dir/Salidas.olean" Salidas.lean
  LEAN_PATH="$dir" lean PuenteFases.lean
-/
import Salidas

namespace PuenteFases
open Salidas

/-- Magnitud de T(-g) para g positivo. -/
def F (g : Nat) : Nat := if g % 2 = 0 then g / 2 else (3*g-1)/2

def referencia : Nat → Nat → Nat
  | 0, g => g
  | k+1, g => referencia k (F g)

def peso : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, g => peso k (F g) + g % 2

theorem traslado (a n g q : Nat) (hg : g > 0) (h : n + g = 2^a*q) :
    iterar a n + referencia a g = 3^(peso a g)*q := by
  induction a generalizing n g q with
  | zero => simpa [iterar, referencia, peso] using h
  | succ a ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at h
    have hp : F g > 0 := by unfold F; split <;> omega
    have he : T n + F g = 2^a * (3^(g % 2) * q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2^a), Nat.mul_assoc]
      rcases (show g % 2 = 0 ∨ g % 2 = 1 by omega) with h0 | h1
      · rw [h0, Nat.pow_zero, Nat.one_mul]
        unfold T F
        split <;> omega
      · rw [h1, Nat.pow_one]
        unfold T F
        split <;> split <;> omega
    rw [iterar, referencia, peso, Nat.pow_add, Nat.mul_assoc]
    exact ih _ _ _ hp he

/-- El exponente de dos descartado es d. Tras el recorte queda u=a-d. -/
theorem libre (n g q d u : Nat) (hn : n + g = 2^(d+u)*q)
    (hd : d ≥ 1) (hu : u ≥ 5) (hq : q > 0) (hg : g ≤ 17) :
    let m := 2^u*q-1
    0 < m ∧ m < n ∧ iterar u m + 1 = 3^u*q := by
  have h1 : 2^u*q ≥ 32 := Nat.le_trans
    (show 32 ≤ 2^u from Nat.pow_le_pow_right (show 0 < 2 by decide) hu)
    (Nat.le_mul_of_pos_right _ hq)
  have h2 : 2^d ≥ 2 := Nat.pow_le_pow_right (show 0 < 2 by decide) hd
  rw [Nat.pow_add, Nat.mul_assoc] at hn
  have h3 := Nat.mul_le_mul_right (2^u*q) h2
  have hx := repetir vuelta1 u (2^u*q-1) q (by omega)
  rw [Nat.one_mul] at hx
  exact ⟨by omega, by omega, hx⟩

theorem cuatro_pares (v : Nat) : iterar 4 (16*v) = v := by
  rw [iterar, paso (8*v) (by omega), iterar, paso (4*v) (by omega)]
  rw [iterar, paso (2*v) (by omega), iterar, paso v (by omega), iterar]

/-- Para g=5 o 17 se conserva el resto 20. La prueba vale en todas las fases
    que cumplan d par ≥ 6 y u ≥ 2. -/
theorem interna (n g q d u : Nat) (hn : n + g = 2^(d+u)*q)
    (hd : d ≥ 6) (hpar : d % 2 = 0) (hu : u ≥ 2) (hq : q > 0)
    (hg : g = 5 ∨ g = 17) :
    let m := 36*(2^u*q)-16
    0 < m ∧ 16*m < 9*n ∧ (n % 27 = 20 → m % 27 = 20) ∧
      iterar (u+2) m + 1 = 3^u*q := by
  rw [Nat.pow_add, Nat.mul_assoc] at hn
  have h2 : 2^d ≥ 64 := Nat.pow_le_pow_right (show 0 < 2 by decide) hd
  have h3 := Nat.mul_le_mul_right (2^u*q) h2
  have hv : 2^u*q > 0 := Nat.mul_pos (Nat.pow_pos (by decide)) hq
  have hmod : 2^d % 3 = 1 := by
    have he : d = 2*(d/2) := by omega
    rw [he, Nat.pow_mul, Nat.pow_mod]
    simp
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro h
    have hm := congrArg (fun w => w % 3) hn
    change (n+g) % 3 = (2^d * (2^u*q)) % 3 at hm
    rw [Nat.mul_mod, hmod, Nat.one_mul, Nat.mod_mod] at hm
    omega
  · obtain ⟨b, rfl⟩ : ∃ b, u = b+2 := ⟨u-2, by omega⟩
    rw [Nat.pow_add, Nat.pow_add, Nat.mul_comm (2^b), Nat.mul_comm (3^b),
        Nat.mul_assoc, Nat.mul_assoc (3^2)]
    have hq' : 2^b*q > 0 := Nat.mul_pos (Nat.pow_pos (by decide)) hq
    have hm : 36*(2^2*(2^b*q))-16 = 16*(2^b*(9*q)-1) := by
      rw [← Nat.mul_assoc (2^b), Nat.mul_comm (2^b) 9, Nat.mul_assoc 9]
      omega
    have hx := repetir vuelta1 b (2^b*(9*q)-1) (9*q)
      (by have := Nat.mul_pos (Nat.pow_pos (n := b) (show 0 < 2 by decide))
                (show 0 < 9*q by omega)
          omega)
    rw [Nat.one_mul] at hx
    rw [hm, show b+2+2 = 4+b by omega, sumar, cuatro_pares, hx,
        ← Nat.mul_assoc, Nat.mul_comm (3^b) 9, Nat.mul_assoc]

theorem interna_uno (n q u : Nat) (hn : n+1 = 2^(3+u)*q) (hu : u ≥ 1)
    (hq : q > 0) :
    let m := (n-7)/2
    0 < m ∧ 16*m < 9*n ∧ (n % 27 = 20 → m % 27 = 20) ∧
      iterar (u+2) m + 1 = 3^u*q := by
  rw [Nat.pow_add, Nat.mul_assoc] at hn
  have h1 : 2^u*q ≥ 2 := Nat.le_trans (Nat.pow_le_pow_right (show 0 < 2 by decide) hu)
    (Nat.le_mul_of_pos_right _ hq)
  refine ⟨by omega, by omega, by omega, ?_⟩
  have hx := repetir vuelta1 u (2^u*q-1) q (by omega)
  rw [Nat.one_mul] at hx
  rw [Nat.add_comm u 2, sumar, iterar, paso (2*(2^u*q-1)) (by omega),
      iterar, paso (2^u*q-1) (by omega), iterar, hx]

theorem empalme (a b i j n m x y : Nat) (hn : iterar a n = y)
    (hm : iterar b m = x) (hc : iterar i y = iterar j x) :
    iterar (a+i) n = iterar (b+j) m := by
  rw [sumar, sumar, hn, hm, hc]

end PuenteFases

#print axioms PuenteFases.traslado
#print axioms PuenteFases.libre
#print axioms PuenteFases.interna
#print axioms PuenteFases.interna_uno
#print axioms PuenteFases.empalme
