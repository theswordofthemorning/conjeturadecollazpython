/- Límite ternario para un primer fallo de Bien. -/
import Triangulo

namespace PotenciasTres
open Salidas Copa FalloMenor

theorem cota {w : Nat} (l : 12≤w) : 96*2^w < 3^w := by
  induction w with
  | zero => omega
  | succ w ih =>
    by_cases b : w+1=12
    · rw [b]; decide
    have s := ih (by omega)
    rw [Nat.pow_succ', Nat.pow_succ' (m:=3)]
    omega

theorem caminos {w v x : Nat} (p : 3^w*v=4*x+1) (b : 1<2^w*v) :
    iterar (w+2) (2^w*v-1)=x ∧ iterar (w+3) (2*(2^w*v)-1)=9*x+2 := by
  have a := Triangulo.racha w (2^w*v-1) v (by omega)
  have c := Triangulo.racha w (2*(2^w*v)-1) (2*v) (by rw [Nat.mul_left_comm (2^w)]; omega)
  rw [Nat.mul_left_comm (3^w)] at c
  rw [sumar w 2,sumar w 3]
  refine ⟨Triangulo.fin (by omega), ?_⟩
  rw [show iterar w (2*(2^w*v)-1)=8*x+1 by omega]
  simp only [iterar]
  rw [paso (x:=8*x+1) (12*x+2) (by omega), paso (x:=12*x+2) (6*x+1) (by omega),
      paso (9*x+2) (by omega)]

theorem limite {w v k : Nat} (p : 3^w*v=4*(9*k+2)+1) (l : 12≤w)
    (h : Antes (9*k+2)) : Bien k := by
  have hv : 0<v := by
    cases v with
    | zero => simp at p
    | succ v => omega
  have c := Nat.mul_lt_mul_of_pos_right (cota l) hv
  rw [Nat.mul_assoc, p] at c
  have b : 1<2^w*v := by
    have s := Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide : 0<2) l)
    omega
  obtain ⟨d,e⟩ := caminos p b
  have a := base completa h (2^w*v-1) (by omega) (by omega)
  have z := base completa h (2*(2^w*v)-1) (by omega) (by omega)
  rw [← avanza _ (w+2),d] at a
  rw [← avanza _ (w+3),e] at z
  obtain ⟨i,r⟩ := a
  obtain ⟨j,s⟩ := z
  unfold Bien
  rw [show 81*k+20=9*(9*k+2)+2 by omega]
  exact ⟨i,j,r.trans s.symm⟩

theorem primero {k : Nat} (h : Antes (9*k+2)) (f : ¬Bien k) :
    ¬3^10 ∣ 4*k+1 := by
  rintro ⟨v,z⟩
  exact f (limite (w:=12) (v:=v) (by omega) (by decide) h)

#print axioms cota
#print axioms caminos
#print axioms limite
#print axioms primero
end PotenciasTres
