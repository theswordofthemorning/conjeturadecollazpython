/- Separación efectiva antes de una fecha dada. -/
import FrecuenciaRama

namespace FrecuenciaSesentaTres
open Salidas TresUnos Copa

def Antes (x h : Nat) := ∃ i, i ≤ h ∧ iterar i x = 1

set_option maxHeartbeats 800000 in
theorem chicos : ∀ k : Fin 206, 0<k.val → iterar 79 k.val ∈ [1,2] := by
  decide +kernel

theorem suelo {x h : Nat} (hx : 0<x) (hn : ¬ Antes x (h+80)) : 206≤x := by
  apply Nat.le_of_not_gt
  intro hl
  have ht : iterar 79 x ∈ [1,2] := chicos ⟨x,hl⟩ hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with hu|hu
  · exact hn ⟨79,by omega,hu⟩
  · exact hn ⟨79+1,by omega,by rw [sumar,hu]; rfl⟩

theorem paso {x : Nat} (hx : 206≤x) :
    2^63*(T x)^63 ≤ 2^(100*(x%2))*x^63 := by
  rw [← Nat.mul_pow]
  by_cases hp : x%2=0
  · have he : 2*T x=x := by unfold T; rw [if_pos hp]; omega
    simp [he,hp]
  have hu : 206*(2*T x)≤619*x := by unfold T; rw [if_neg hp]; omega
  have hl := Nat.pow_le_pow_left hu 63
  rw [Nat.mul_pow,Nat.mul_pow 619] at hl
  rw [show x%2=1 by omega,Nat.mul_one]
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans hl (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel))) (by decide : 0<206^63)

theorem demorar {x h i : Nat} (ht : Antes (iterar i x) h) : Antes x (i+h) := by
  obtain ⟨a,ha,he⟩ := ht
  exact ⟨i+a,by omega,by rw [sumar,he]⟩

theorem producto {x h : Nat} (hx : 0<x) (hn : ¬ Antes x (h+80)) :
    0<iterar h x ∧ 2^(63*h)*(iterar h x)^63 ≤ 2^(100*peso h x)*x^63 := by
  induction h generalizing x with
  | zero =>
    simpa only [iterar,peso,Nat.mul_zero,Nat.pow_zero] using And.intro hx (Nat.le_refl (1*x^63))
  | succ h ih =>
    have hs := suelo hx hn
    have hp : 0<T x := by unfold T; split <;> omega
    have ht : ¬ Antes (T x) (h+80) := by
      intro he
      apply hn
      rw [show h+1+80=1+(h+80) by omega]
      exact demorar (i:=1) he
    obtain ⟨h₁,h₂⟩ := ih hp ht
    refine ⟨h₁,?_⟩
    rw [peso,iterar,Nat.mul_succ,Nat.mul_add 100,Nat.pow_add,Nat.pow_add]
    have he := Nat.mul_le_mul_left (2^63) h₂
    rw [Nat.mul_left_comm (2^63) (2^(100*_)), ← Nat.mul_assoc,
        Nat.mul_comm (2^63) (2^(63*h))] at he
    rw [Nat.mul_assoc (2^(100*_))]
    exact Nat.le_trans he (Nat.mul_le_mul_left _ (paso hs))

theorem alto {x h : Nat} (hx : 0<x) (hn : ¬ Antes x (h+80)) :
    63*h < 100*peso h x+63*(x.log2+1) := by
  obtain ⟨hp,he⟩ := producto hx hn
  have h1 := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n:=63) hp)) he
  have h2 := Nat.pow_lt_pow_left (Nat.lt_log2_self (n:=x)) (by decide : 63≠0)
  have h3 := Nat.lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left h2 (Nat.pow_pos (by decide)))
  rw [← Nat.pow_mul,Nat.mul_comm (x.log2+1),← Nat.pow_add] at h3
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h3

#print axioms chicos
#print axioms paso
#print axioms alto
end FrecuenciaSesentaTres
