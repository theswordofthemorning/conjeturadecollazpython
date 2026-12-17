/-
  Base de los tres unos binarios. El mapa es T de Salidas.lean.
  El árbol concreto se verifica en CoberturaTres.lean.
-/
import Copa

namespace TresUnos
open Copa Salidas

def peso : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x => peso k (T x) + x % 2

theorem trasladar (k x q : Nat) :
    iterar k (x + 2^k*q) = iterar k x + 3^(peso k x)*q := by
  induction k generalizing x q with
  | zero => simp [peso, iterar]
  | succ k ih =>
    have h : T (x + 2^(k+1)*q) = T x + 2^k*(3^(x%2)*q) := by
      rw [Nat.pow_succ', Nat.mul_assoc, ← Nat.mul_assoc (2^k), Nat.mul_comm (2^k) (3^_),
          Nat.mul_assoc]
      rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h | h
      · rw [h, Nat.pow_zero, Nat.one_mul]
        unfold T
        split <;> omega
      · rw [h, Nat.pow_one]
        unfold T
        split <;> split <;> omega
    rw [iterar, h, ih, iterar, peso, Nat.pow_add, Nat.mul_assoc]

def Visita (x h d c : Nat) : Prop :=
  ∃ m i j, m % 8 = 7 ∧ m ≤ c ∧ i ≤ h ∧ j ≤ d ∧ iterar i x = iterar j m

inductive Arbol where
  | hoja (z c j : Nat)
  | paridad (par impar : Arbol)

def comprueba : Arbol → Nat → Nat → Bool
  | .hoja z c j, x, i =>
    decide (z % 8 = 7 ∧ (2^j*c) % 8 = 0 ∧ z ≤ 2*x+1 ∧ 2^j*c ≤ 2*(2^i*27) ∧
      i ≤ 21 ∧ j ≤ 11 ∧ iterar i x = iterar j z ∧ 3^(peso i x)*27 = 3^(peso j z)*c)
  | .paridad a b, x, i =>
    comprueba a x (i+1) && comprueba b (x+2^i*27) (i+1)

theorem correcto (a : Arbol) (x i : Nat) (ha : comprueba a x i = true) (k : Nat) :
    let n := x + 2^i*27*k
    Visita n 21 11 (2*n+1) := by
  induction a generalizing x i k with
  | hoja z c j =>
    simp only [comprueba, decide_eq_true_eq] at ha
    obtain ⟨hz, hc, hz', hc', hi, hj, he, hp⟩ := ha
    refine ⟨z + 2^j*c*k, i, j, ?_, ?_, hi, hj, ?_⟩
    · rw [Nat.add_mod, Nat.mul_mod (2^j*c), hc, hz]
      simp
    · have hh := Nat.mul_le_mul_right k hc'
      rw [Nat.mul_assoc 2 (2^i*27)] at hh
      omega
    · rw [Nat.mul_assoc (2^i), Nat.mul_assoc (2^j), trasladar, trasladar, he,
          ← Nat.mul_assoc (3^_), ← Nat.mul_assoc (3^_), hp]
  | paridad a b ia ib =>
    simp only [comprueba, Bool.and_eq_true] at ha
    have hm : 2^(i+1)*27 = 2^i*27*2 := by
      rw [Nat.pow_succ', Nat.mul_assoc, Nat.mul_comm 2]
    by_cases hk : k % 2 = 0
    · have h := ia x (i+1) ha.1 (k/2)
      rw [hm, Nat.mul_assoc (2^i*27), show 2*(k/2) = k by omega] at h
      exact h
    · have h := ib (x+2^i*27) (i+1) ha.2 (k/2)
      have e : x+2^i*27+2^(i+1)*27*(k/2) = x+2^i*27*k := by
        rw [hm, Nat.mul_assoc (2^i*27)]
        conv => rhs; arg 2; arg 2; rw [show k = 2*(k/2)+1 by omega]
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [e] at h
      exact h

theorem once (x : Nat) (h : x % 16 = 11) :
    (2*x+1) % 8 = 7 ∧ iterar 4 x = iterar 5 (2*x+1) := by
  have hx : x = 11 + 2^4*(x/16) := by omega
  have hm : 2*x+1 = 23 + 2^5*(x/16) := by omega
  refine ⟨by omega, ?_⟩
  conv => lhs; rw [hx, trasladar]
  conv => rhs; rw [hm, trasladar]
  rfl

set_option maxRecDepth 4096 in
theorem ejemploP (k : Nat) :
    iterar 105 (196607 + 2^105*(27*k)) = iterar 3 (44381 + 2^3*(3^63*(27*k))) ∧
    44381 + 2^3*(3^63*(27*k)) < 196607 + 2^105*(27*k) := by
  rw [trasladar, trasladar, show iterar 105 196607 = iterar 3 44381 by decide +kernel,
      show peso 105 196607 = 64 by decide +kernel, show peso 3 44381 = 1 by decide,
      ← Nat.mul_assoc (3^1)]
  exact ⟨rfl, by omega⟩

end TresUnos
#print axioms TresUnos.correcto
#print axioms TresUnos.once
#print axioms TresUnos.ejemploP
