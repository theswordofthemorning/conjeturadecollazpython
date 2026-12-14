/- La versión restringida de LBH daría un plazo lineal en el número de bits. -/
import TresNiveles

namespace TresNiveles
open Salidas TresUnos FrecuenciaSesentaTres Copa

theorem aplicar {u q d w k A C : Nat} (hu : 0<u) (hs : u≤654) (hm : Margen u q d w)
    (he : 27*A*(654*k)^C < 2^k) (hc : Cota u q k C) : Nivel u q d w k A := by
  intro y hy hp
  have h₁ := Nat.pow_le_pow_left hm k
  rw [Nat.mul_pow (2^(d+1)), ← Nat.pow_mul, Nat.add_mul, Nat.one_mul, Nat.pow_add,
    Nat.mul_pow (3^w), ← Nat.pow_mul 3] at h₁
  have h₂ := Nat.le_trans h₁ (Nat.mul_le_mul_left _ (hc y hy hp))
  rw [← Nat.mul_assoc (3^(w*k)), ← Nat.mul_assoc (3^(w*k))] at h₂
  have hb := Nat.le_of_mul_le_mul_right h₂ (Nat.pow_pos (Nat.pow_pos hu))
  have hl := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left (27*A) (Nat.pow_le_pow_left (Nat.mul_le_mul_right k hs) C)) he
  have hl' := Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left hl (Nat.pow_pos (by decide))) hb
  rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm (2^(d*k)) 27] at hl'
  exact Nat.lt_of_mul_lt_mul_right hl'

theorem desde_tres {k C A : Nat} (he : 27*A*(654*k)^C < 2^k) (h : Restriccion C k) :
    Tres k A := by
  obtain ⟨m₁,m₂,m₃⟩ := margenes
  exact ⟨aplicar (by decide) (by decide) m₁ he h.1,
    aplicar (by decide) (by decide) m₂ he h.2.1,
    aplicar (by decide) (by decide) m₃ he h.2.2⟩

def escala (x C : Nat) := 32*(x.log2+66+C*C)

theorem logaritmo {k C : Nat} (hk : 2048 ≤ k) (hc : 16*(C*C) ≤ k) :
    2*((11+k.log2)*C) ≤ k := by
  have h : 11≤k.log2 := by
    apply Nat.le_of_not_gt
    intro hh
    have := (Nat.log2_lt (n:=k) (by omega)).mp hh
    omega
  have h₁ := Nat.mul_le_mul_right C (show 11+k.log2 ≤ 2*k.log2 by omega)
  rw [Nat.mul_assoc] at h₁
  by_cases hb : 4*C ≤ k.log2
  · have h₂ := Nat.mul_le_mul_left k.log2 hb
    rw [Nat.mul_left_comm] at h₂
    have h₃ := Nat.le_trans (CuatroNiveles.cuadrado k.log2 (by omega))
      (Nat.log2_self_le (n:=k) (by omega))
    omega
  · have h₂ := Nat.mul_le_mul_right C (show k.log2 ≤ 4*C by omega)
    rw [Nat.mul_assoc] at h₂
    omega

theorem cabe (x C : Nat) : 27*(2*x)*(654*escala x C)^C < 2^escala x C := by
  let k := escala x C
  have h₀ : 2048 ≤ k := by unfold k escala; omega
  have h₁ : 16*(C*C) ≤ k := by unfold k escala; omega
  have h₂ := logaritmo h₀ h₁
  have ha : 27*(2*x) ≤ 2^(x.log2+7) := by
    have := Nat.mul_le_mul_left 64 (Nat.le_of_lt (Nat.lt_log2_self (n:=x)))
    rw [show x.log2+7=6+(x.log2+1) by omega,Nat.pow_add]
    omega
  have hu := Nat.mul_le_mul (by decide : 654 ≤ 2^10) (Nat.le_of_lt (Nat.lt_log2_self (n:=k)))
  have he := Nat.mul_le_mul ha (Nat.pow_le_pow_left hu C)
  rw [← Nat.pow_add,← Nat.pow_mul,← Nat.pow_add] at he
  apply Nat.lt_of_le_of_lt he
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr
  rw [show 10+(k.log2+1)=11+k.log2 by omega]
  have : k=32*(x.log2+66+C*C) := rfl
  change _ < k
  omega

theorem tiempo {C : Nat} (h : ∀ k, 0 < k → Restriccion C k) {x : Nat} (hx : 0<x) :
    Antes x (20929*x.log2 + 20928*(66+C*C) + 81) := by
  have he := desde_tres (cabe x C) (h (escala x C) (by unfold escala; omega))
  have hm : 63*(x.log2+2) ≤ 2*escala x C := by unfold escala; omega
  rw [show 20929*x.log2 + 20928*(66+C*C) + 81 = 654*escala x C+x.log2+81 by
    unfold escala; omega]
  exact plazo hx hm he

theorem desde_lbh {C : Nat} (h : ∀ k, 0 < k → Restriccion C k) {x : Nat} (hx : 0<x) :
    Llega x := by
  obtain ⟨i,_,hi⟩ := tiempo h hx
  exact ⟨i,hi⟩

#print axioms desde_tres
#print axioms cabe
#print axioms tiempo
#print axioms desde_lbh
end TresNiveles
