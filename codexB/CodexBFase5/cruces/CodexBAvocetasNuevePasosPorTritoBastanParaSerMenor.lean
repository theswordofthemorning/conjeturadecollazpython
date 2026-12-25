import CodexBAvocetasUnaContinuacionTernariaDaLaRachaElegida

/- Codex B · R2108 · Avocetas. Dos tercios en cada paso de la
racha compensan los pasos inversos. El socio obtenido al final
es positivo y menor incluso en el primer punto de la progresión. -/
namespace CodexBAvocetasNuevePasosPorTritoBastanParaSerMenor
open Salidas (iterar T)
open Reinicios (peso)
open CodexBAvocetasElSumandoDeLaColumna (identidad)

variable {P k x y : ℕ}

theorem margen (p : 2≤P) (h : k≤9*P) : 2^k*2 < 3^(6*P) := by
  refine (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by decide : 0<2) h)).trans_lt ?_
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [Nat.mul_add,Nat.mul_add,pow_add,pow_add,Nat.mul_right_comm]
  have a : 2^(9*n)≤3^(6*n) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact (Nat.mul_lt_mul_of_pos_right (by decide : 2^(9*2)*2<3^(6*2))
    (by positivity : 0<2^(9*n))).trans_le (Nat.mul_le_mul_left _ a)

theorem orden (p : 2≤P) (h : k≤9*P) (f : 0<x)
    (g : iterar k y=T x) (w : peso k y=6*P) :
    y<x ∧ 2^k*3≤2*3^(6*P) := by
  have u := margen p h
  have e := identidad k y
  rw [g,w] at e
  have v : T x≤2*x := by unfold T;split <;> omega
  refine ⟨Nat.lt_of_mul_lt_mul_left (a:=3^(6*P)) ?_,by omega⟩
  calc
    _ ≤ 2^k*T x := by omega
    _ ≤ 2^k*(2*x) := Nat.mul_le_mul_left _ v
    _ < _ := by rw [←mul_assoc];exact Nat.mul_lt_mul_of_pos_right u f

end CodexBAvocetasNuevePasosPorTritoBastanParaSerMenor
#print axioms CodexBAvocetasNuevePasosPorTritoBastanParaSerMenor.margen
#print axioms CodexBAvocetasNuevePasosPorTritoBastanParaSerMenor.orden
