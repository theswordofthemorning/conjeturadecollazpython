import CodexBAvocetasLasDosPendientes

/- Codex B · R819 · Avocetas. Al encerrar cada pendiente entre dos enteros consecutivos sobre H se conservan las soluciones, incluidos los dos bordes. -/
namespace CodexBAvocetasRedondeoPorFuera
open CodexBAvocetasLasDosPendientes (Cerca error)
variable {H R e C A L y z f p q x : ℤ}

def Dentro (H R e C x p q : ℤ) :=
  (2*R-H)*x ≤ (H*q+e-R*(p+q))*C ∧
  (H-2*(R+1))*x ≤ ((R+1)*(p+q)+e-H*q)*C

theorem redondea (g : Cerca f C A L y z) (l : 0<f) (u : 0≤C)
    (b : 0<A+L) (v : 0≤H) (m : 16*H≤e*f) (t : 0≤y+z)
    (a : R*(A+L)≤H*A) (d : H*A≤(R+1)*(A+L)) :
    R*(y+z)≤H*z+e*C ∧ H*z≤(R+1)*(y+z)+e*C := by
  have h := error g l u b v m
  have h₁ := (mul_le_mul_of_nonneg_left (le_abs_self (A*y-L*z)) v).trans h
  have h₂ := (mul_le_mul_of_nonneg_left (neg_le_abs (A*y-L*z)) v).trans h
  constructor
  · apply le_of_mul_le_mul_right _ b
    linear_combination mul_le_mul_of_nonneg_right a t + h₁
  apply le_of_mul_le_mul_right _ b
  linear_combination mul_le_mul_of_nonneg_right d t + h₂

theorem conserva (g : Cerca f C A L (x+C*p) (x+C*q)) (l : 0<f) (u : 0≤C)
    (b : 0<A+L) (v : 0≤H) (m : 16*H≤e*f) (t : 0≤x+C*p+(x+C*q))
    (a : R*(A+L)≤H*A) (d : H*A≤(R+1)*(A+L)) :
    Dentro H R e C x p q := by
  obtain ⟨i,j⟩ := redondea g l u b v m t a d
  constructor
  · linear_combination i
  linear_combination j

end CodexBAvocetasRedondeoPorFuera
#print axioms CodexBAvocetasRedondeoPorFuera.redondea
#print axioms CodexBAvocetasRedondeoPorFuera.conserva
