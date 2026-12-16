/- Ningún plazo fijo alcanza todos los ejemplos de la clase 66.
   Los desacuerdos se comparan con dos relojes independientes. -/
import Triangulo

namespace AltosTriangulo
open Salidas FalloMenor

theorem levantar (h b : Nat) : ∃ u m, b≤u ∧ 729*u+597=2^h*m := by
  induction h with
  | zero => exact ⟨b,729*b+597,Nat.le_refl _,by simp⟩
  | succ h ih =>
    obtain ⟨u,m,l,e⟩ := ih
    by_cases p : m%2=0
    · refine ⟨u,m/2,l,?_⟩
      rw [e, Nat.pow_succ, Nat.mul_assoc, show 2*(m/2)=m by omega]
    · refine ⟨u+2^h,(m+729)/2,Nat.le_trans l (Nat.le_add_right _ _),?_⟩
      rw [Nat.pow_succ,Nat.mul_assoc,show 2*((m+729)/2)=m+729 by omega,
          Nat.mul_add,Nat.mul_add,← e, Nat.mul_comm (2^h)]
      omega

theorem primero {x h i m : Nat} (e : x+1=2^(h+3)*m) (l : i≤h) :
    x ≤ iterar i x ∧ iterar i x % 8 = 7 := by
  let v := 2^(h-i)*m
  have a : x+1=2^i*(8*v) := by
    rw [e,show h+3=i+((h-i)+3) by omega, Nat.pow_add, Nat.pow_add 2 (h-i),
        Nat.mul_assoc, Nat.mul_comm (2^(h-i)), Nat.mul_assoc]
  have b := Triangulo.racha i x (8*v) a
  have d := Nat.mul_le_mul_right (8*v) (Nat.pow_le_pow_left (by decide : 2≤3) i)
  rw [← a, ← b] at d
  rw [Nat.mul_left_comm] at b
  omega

def Fase (x y a : Nat) :=
  (a=7 ∧ 9*x+2≤y) ∨ (a=10 ∧ 27*x+7≤2*y) ∨ (a=5 ∧ 27*x+7≤4*y)

theorem segundo {x y a h j m : Nat} (e : y+a=2^(h+3)*m) (z : Fase x y a)
    (l : j≤h) : x ≤ iterar j y ∧ iterar j y % 8 ≠ 7 := by
  induction j generalizing h y a m with
  | zero =>
    rw [Nat.add_comm h, Nat.pow_add,Nat.mul_assoc] at e
    unfold Fase at z
    simp only [iterar]
    omega
  | succ j ih =>
    cases h with
    | zero => omega
    | succ h =>
      rw [show h.succ+3=(h+3)+1 by omega, Nat.pow_succ', Nat.mul_assoc] at e
      have p : y+a=16*(2^h*m) := by
        rw [Nat.add_comm h, Nat.pow_add, Nat.mul_assoc] at e
        omega
      rw [abrir]
      rcases z with ⟨r,b⟩ | ⟨r,b⟩ | ⟨r,b⟩
      · apply ih (h:=h) (a:=10) (m:=3*m) _ _ (by omega)
        · rw [Nat.mul_left_comm]; unfold T; split <;> omega
        · unfold Fase T; split <;> omega
      · apply ih (h:=h) (a:=5) (m:=m) _ _ (by omega)
        · unfold T; split <;> omega
        · unfold Fase T; split <;> omega
      · apply ih (h:=h) (a:=7) (m:=3*m) _ _ (by omega)
        · rw [Nat.mul_left_comm]; unfold T; split <;> omega
        · unfold Fase T; split <;> omega

theorem altos (h b : Nat) : ∃ k, b≤k ∧ k%81=66 ∧ (Antes (9*k+2) → Bien k) ∧
    ∀ i≤h, ∀ j≤h, 9*k+2≤iterar i (9*k+2) ∧ 9*k+2≤iterar j (81*k+20) ∧
                    iterar i (9*k+2)≠iterar j (81*k+20) := by
  obtain ⟨u,m,l,e⟩ := levantar (h+3) b
  refine ⟨81*u+66,by omega,by omega,Triangulo.sesentaSeis u,?_⟩
  intro i a j c
  have r := primero (x:=9*(81*u+66)+2) (m:=m) (by omega) a
  have s := segundo (x:=9*(81*u+66)+2) (y:=81*(81*u+66)+20) (a:=7) (m:=9*m)
    (by rw [Nat.mul_left_comm]; omega) (Or.inl ⟨rfl,by omega⟩) c
  omega

#print axioms levantar
#print axioms primero
#print axioms segundo
#print axioms altos
end AltosTriangulo
