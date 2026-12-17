/- Comparación de potencias para obtener una cota binomial
   sin logaritmos ni uso de aritmética de punto flotante. -/
import ModaBinomial
namespace EntropiaEntera
open BinomioExcursion MasaBinomial ModaBinomial
variable {a b n w m t E : Nat}

theorem repartir {i j k l : Nat} (bajo : b≤a) (h : i≤k) (s : i+j=k+l) :
    a^i*b^j≤a^k*b^l := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show j=u+l by omega,Nat.pow_add,Nat.pow_add]
  simp only [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bajo u))

theorem ajuste (bajo : b≤a) (p : m≤n) (g : m*(a+b)≤(n+1)*a) :
    (b*(a^m*b^(n-m)))^(a+b) ≤ (a^a*b^b)^(n+1) := by
  rw [Nat.mul_left_comm b,← Nat.pow_succ',Nat.mul_pow,Nat.mul_pow,
    ← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul]
  refine repartir bajo (by rw [Nat.mul_comm a]; exact g) ?_
  rw [← Nat.add_mul,← Nat.add_mul,show m+(n-m+1)=n+1 by omega,Nat.mul_comm]

theorem trasladar (d : 0<b) (bajo : b≤a) (p : m≤n) (g : m*(a+b)≤(n+1)*a)
    (c : 2^t*a^a*b^b<(a+b)^(a+b)) (u : E*(a+b)≤t*(n+1)) :
    2^E*(b*(a^m*b^(n-m)))≤(a+b)^(n+1) := by
  have y := ajuste bajo p g
  have h := Nat.pow_le_pow_left (Nat.le_of_lt c) (n+1)
  rw [Nat.mul_assoc (2^t),Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul (a+b)] at h
  apply Nat.le_of_not_lt
  intro e
  have s := Nat.pow_lt_pow_left e (by omega : a+b≠0)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm (n+1) (a+b)] at s
  exact Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) u) y) h) s

theorem cota (d : 0<b) (bajo : b≤a) (h : n≤2*w) (v : w*(a+b)≤n*a)
    (c : 2^t*a^a*b^b<(a+b)^(a+b)) (u : E*(a+b)≤t*(n+1)) :
    2^E*b≤(a+b)*((n+1)*elegir n w) := by
  obtain ⟨m,p,g,r⟩ := posicion a n b d
  have l : w≤m := by
    have y := Nat.lt_of_le_of_lt v
      (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self n)
        (by omega : 0<a)) r)
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right y)
  have z := maximo a b n m (cima d p g r)
  have q := binomio h l p
  have A := Nat.pow_pos (n:=m) (show 0<a by omega)
  have B := Nat.pow_pos (n:=n-m) d
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos A B)
  calc
    _ = 2^E*(b*(a^m*b^(n-m))) := by ac_rfl
    _ ≤ (a+b)^(n+1) := trasladar d bajo p g c u
    _ = (a+b)*(a+b)^n := Nat.pow_succ'
    _ ≤ (a+b)*((n+1)*termino a b n m) := Nat.mul_le_mul_left _ z
    _ ≤ (a+b)*((n+1)*(elegir n w*a^m*b^(n-m))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ q)))
    _ = _ := by ac_rfl

end EntropiaEntera
#print axioms EntropiaEntera.ajuste
#print axioms EntropiaEntera.trasladar
#print axioms EntropiaEntera.cota
