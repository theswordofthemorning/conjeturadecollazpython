/- Verificación parcial de MARGEN_VARIABLE.md. -/
import AlcanceDoce
import TresUnos

namespace MargenVariable
open Salidas TresUnos AlcanceDoce

theorem referenciaVariable {z p e w : Nat} (h : Cota z p e w) (r a B : Nat)
    (ha : 10*r+4*B+6 ≤ a) (hn : a ≤ p + e + 3*r) (he : e ≤ r+B)
    (hz : z ≤ 3^(r+1)) : w = 0 := by
  have hl := incompatible (r+1+e) (p-3*(r+1+e)) (by omega)
  rw [show 3*(r+1+e)+(p-3*(r+1+e)) = p by omega, Nat.pow_add 3 (r+1)] at hl
  have hp := Nat.lt_of_le_of_lt (Nat.le_trans (producto h)
    (Nat.mul_le_mul_right (2^p) (Nat.mul_le_mul_right (3^e) hz))) hl
  by_cases hw : w = 0
  · exact hw
  · have ht := Nat.mul_le_mul_left (3^p) (show 1 ≤ w by omega)
    rw [Nat.mul_one] at ht
    omega

def origen (u : Nat) := 786427 + 262144*u

theorem sitio (u : Nat) : iterar 18 (origen u) = 1594318 + 531441*u := by
  unfold origen
  rw [show 262144 = 2^18 by decide, trasladar,
    show iterar 18 786427 = 1594318 by decide +kernel,
    show 3^(peso 18 786427) = 531441 by decide +kernel]

def Temprano (u : Nat) : Prop :=
  ∃ m j, 0 < m ∧ m < origen u ∧ j ≤ 35 ∧ iterar j m = iterar 18 (origen u)

inductive Ternario where
  | hueco
  | hoja (m j : Nat)
  | nodo (cero uno dos : Ternario)

def compruebaT : Ternario → Nat → Nat → Bool
  | .hueco, _, _ => true
  | .hoja m j, u, d =>
    decide (d ≤ 11 ∧ 0 < m ∧ m < origen u ∧ j ≤ 35 ∧ 2^j ≤ 262144*3^d ∧
      iterar j m = 1594318 + 531441*u ∧ peso j m = 12+d)
  | .nodo a b c, u, d =>
    compruebaT a u (d+1) && compruebaT b (u+3^d) (d+1) &&
      compruebaT c (u+2*3^d) (d+1)

def admite : Ternario → Nat → Bool
  | .hueco, _ => false
  | .hoja .., _ => true
  | .nodo a b c, k =>
    if k%3 = 0 then admite a (k/3) else if k%3 = 1 then admite b (k/3) else admite c (k/3)

def masa : Ternario → Nat → Nat
  | .hueco, _ => 0
  | .hoja .., h => 3^h
  | .nodo a b c, h => masa a (h-1) + masa b (h-1) + masa c (h-1)

def hojas : Ternario → Nat
  | .hueco => 0
  | .hoja .. => 1
  | .nodo a b c => hojas a + hojas b + hojas c

theorem rama (u d k i : Nat) (h : k%3 = i) :
    u+i*3^d + 3^(d+1)*(k/3) = u + 3^d*k := by
  rw [Nat.pow_succ, Nat.mul_assoc (3^d), Nat.add_assoc, Nat.mul_comm i,
      ← Nat.mul_add, show i+3*(k/3) = k by omega]

theorem visita (t : Ternario) (u d k : Nat)
    (h : compruebaT t u d = true) (hk : admite t k = true) :
    Temprano (u+3^d*k) := by
  induction t generalizing u d k with
  | hueco => simp [admite] at hk
  | hoja m j =>
    simp only [compruebaT, decide_eq_true_eq] at h
    obtain ⟨_, hm, hm', hj, hp, ht, hs⟩ := h
    refine ⟨m+2^j*k, j, by omega, ?_, hj, ?_⟩
    · have hl := Nat.mul_le_mul_right k hp
      unfold origen at *
      rw [Nat.mul_add, ← Nat.mul_assoc]
      omega
    · rw [trasladar, ht, hs, sitio, Nat.pow_add, Nat.mul_add, Nat.mul_assoc (3^12)]
      omega
  | nodo a b c ia ib ic =>
    simp only [compruebaT, Bool.and_eq_true] at h
    simp only [admite] at hk
    split at hk
    · rename_i e
      rw [← rama u d k 0 e, Nat.zero_mul, Nat.add_zero]
      exact ia _ _ _ h.1.1 hk
    · split at hk
      · rename_i e
        rw [← rama u d k 1 e, Nat.one_mul]
        exact ib _ _ _ h.1.2 hk
      · rw [← rama u d k 2 (by omega)]
        exact ic _ _ _ h.2 hk

theorem pareja (n : Nat) :
    iterar 2 (12*n+8) = iterar 2 (4*n+2) ∧
    peso 2 (4*n+2) = peso 2 (12*n+8) + 1 := by
  have e : T (12*n+8) = 6*n+4 := paso _ (Or.inl (by omega))
  have f : T (4*n+2) = 2*n+1 := paso _ (Or.inl (by omega))
  have g : T (6*n+4) = 3*n+2 := paso _ (Or.inl (by omega))
  have h : T (2*n+1) = 3*n+2 := paso _ (Or.inr (by omega))
  simp only [iterar, peso, e, f, g, h]
  exact ⟨True.intro, by omega⟩

end MargenVariable
#print axioms MargenVariable.pareja
#print axioms MargenVariable.referenciaVariable
#print axioms MargenVariable.visita
