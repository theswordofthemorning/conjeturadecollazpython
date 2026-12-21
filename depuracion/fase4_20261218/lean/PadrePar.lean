import ReservaPar
import FueraBordes

/- Para 65535 el último origen que hay que mirar es él mismo.
   La única fecha relevante es el paso 16. -/
namespace RelojPar
open Salidas Reinicios
variable {z h n : ℕ}

theorem sin_banda (p : 0 < z) (l : z < 65535) (i k : ℕ) :
    ¬ banda k (iterar 16 65535) (iterar i z) := by
  have f := BordesPar.destino16 p l i k
  rw [mul_comm (iterar 16 65535 + 1)] at f
  unfold banda
  omega

theorem alcanza (e : banda h (iterar 16 65535) (iterar n 65535)) : n = 16 := by
  by_cases h' : 48 ≤ n
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h'
    rw [sumar,show iterar 48 65535=47939 by decide +kernel] at e
    exact (sin_banda (by decide : 0<47939) (by decide) i h e).elim
  have d : iterar 16 65535 ≤ iterar n 65535 := by
    have c : 2^h ≤ 3^h := Nat.pow_le_pow_left (by decide) _
    have g : iterar 16 65535 ≤ 3^h*iterar 16 65535 :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have q := e.1
    rw [mul_add,mul_one] at q
    omega
  have m : ∀ i : Fin 48, iterar 16 65535 ≤ iterar i.val 65535 → i.val=16 := by
    decide +kernel
  exact m ⟨n,by omega⟩ d

theorem caso : reserva 65535 := by
  intro z n h p e
  have b : 65535 ≤ z := by
    by_contra! l
    exact sin_banda p l n h e
  refine ⟨b,?_⟩
  intro g
  rw [show peso 16 65535=16 by decide +kernel,
      show iterar 16 65535=43046720 by decide +kernel] at g
  have j : z=65535 := by norm_num at g; omega
  subst z
  rw [alcanza e,pow_add,←mul_assoc]
  exact Nat.le_mul_of_pos_right _ (by positivity)

#print axioms alcanza
#print axioms caso
end RelojPar
