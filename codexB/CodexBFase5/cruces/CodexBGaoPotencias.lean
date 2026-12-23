import CodexBGaoPorTres

/- Codex B · Cualquier par de pasos impares con cociente potencia
   de 3 hereda la densidad de GAO. Acotamos los fallos con sólo
   dos niveles de la sucesión original. -/
namespace CodexBGaoPotencias
open Salidas Reinicios Finset CodexBGaoPorTres
open CodexBHuecosBinomiales CodexBPendientesImpares
attribute [local irreducible] T iterar peso E F
variable {x y z a b c n D k : ℕ}

theorem iguales (p : Odd a) (D x : ℕ) : E D 0 a x a ≤ x*F D := by
  induction x with
  | zero =>
    have h : errores D 0 a 0 a=∅ := by ext i;simp [errores,Une]
    rw [E,h,card_empty,zero_mul]
  | succ x ih =>
    rw [Nat.succ_mul]
    exact (triangulo D 0 a x a (x+1) a).trans (Nat.add_le_add ih (borde p _ _))

theorem triple (p : Odd a) (D : ℕ) :
    E D 0 a 0 (3*a) ≤ F (D+1)+2*F D := by
  apply (triangulo D 0 a 2 (3*a) 0 (3*a)).trans
  rw [simetria D 2]
  exact Nat.add_le_add (CodexBGaoPorTres.triple p D 0)
    (iguales ((by decide : Odd (3:ℕ)).mul p) D 2)

theorem pasos (p : Odd k) (D h : ℕ) :
    E D 0 k 0 (3^h*k) ≤ h*(F (D+1)+2*F D) := by
  induction h with
  | zero =>
    rw [pow_zero,one_mul]
    exact (iguales p D 0).trans_eq (by rw [zero_mul,zero_mul])
  | succ h ih =>
    rw [pow_succ',mul_assoc 3 (3^h) k,Nat.succ_mul h]
    exact (triangulo D 0 k 0 (3^h*k) 0 (3*(3^h*k))).trans (Nat.add_le_add ih
      (triple (a:=3^h*k) (((by decide : Odd (3:ℕ)).pow).mul p) D))

theorem una (p : Odd k) (D x h : ℕ) :
    E D 0 k x (3^h*k) ≤ h*(F (D+1)+2*F D)+x*F D :=
  (triangulo _ _ _ _ _ _ _).trans (Nat.add_le_add (pasos p _ _)
    (iguales (((by decide : Odd (3:ℕ)).pow).mul p) _ _))

theorem ambas (p : Odd k) (D x h y j : ℕ) :
    E D x (3^h*k) y (3^j*k) ≤ (x+y+2*(h+j))*F D+(h+j)*F (D+1) := by
  apply (triangulo D x (3^h*k) 0 k y (3^j*k)).trans
  rw [simetria D x]
  exact (Nat.add_le_add (una p D x h) (una p D y j)).trans_eq (by ring)

theorem gao_inferior (D m : ℕ) : D.choose m≤F D := by
  have a := limite (by decide : Odd (1:ℕ)) (by decide : Odd (1:ℕ))
    (.inl (by decide : (0:ℕ)≠1)) D m
  have b := total D 0 1 1 1
  have c := borde (by decide : Odd (1:ℕ)) D 0
  norm_num at c
  omega

end CodexBGaoPotencias
#print axioms CodexBGaoPotencias.iguales
#print axioms CodexBGaoPotencias.triple
#print axioms CodexBGaoPotencias.pasos
#print axioms CodexBGaoPotencias.ambas
#print axioms CodexBGaoPotencias.gao_inferior

