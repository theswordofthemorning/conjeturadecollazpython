import ColaTreinta

/- Precio entero antes de dividir por dos en cada paso. La desigualdad
   alta que se necesita en el criterio es uniforme en la longitud. -/
namespace PrecioCamino
open Finset Salidas Reinicios Cota PrimeraAfin ColaTreinta
variable {d x y z q i j : ℕ}

def bruto (d x : ℕ) := 3^peso d x * x

theorem primer (x : ℕ) : 3^(x%2)*x+x%2=2*T x := by
  by_cases e : x%2=0
  · rw [e,pow_zero,T,ite_eq_left e]
    omega
  · rw [show x%2=1 by omega,pow_one,T,ite_eq_right e]
    omega

theorem separa (d x : ℕ) :
    bruto (d+1) x + 3^peso d (T x)*(x%2)=2*bruto d (T x) := by
  unfold bruto
  rw [peso,pow_add]
  linarith only [Nat.mul_le_mul_left (3^peso d (T x)) (primer x).le,
    Nat.mul_le_mul_left (3^peso d (T x)) (primer x).ge]

theorem par (d x : ℕ) : bruto (d+1) (2*x)=2*bruto d x := by
  have h := separa d (2*x)
  simpa [T] using h

theorem impar (d x : ℕ) (h : x%2=1) :
    2*(3*x)*bruto d (T x)=(3*x+1)*bruto (d+1) x := by
  have a := separa d x
  rw [h,mul_one] at a
  have b : bruto (d+1) x=3^peso d (T x)*(3*x) := by
    unfold bruto
    rw [peso,h,pow_add,pow_one]
    ring
  linarith only [congrArg (fun n => n*(3*x)) a,b]

theorem cota (d x : ℕ) (hx : 0<x) :
    (2:ℚ)^d*iterar d x ≤ (bruto d x : ℚ)+2^d*iterar d x*ColaTreinta.rec d x := by
  induction d generalizing x with
  | zero => simp [iterar,bruto,peso,ColaTreinta.rec]
  | succ d ih =>
    have h := ih (T x) (BasesPadres.positivo 1 x hx)
    have i := BasesPadres.cota d (T x)
    have a : (3:ℚ)^peso d (T x)*(x%2:ℕ) ≤
        2*(2:ℚ)^d*iterar d (T x)*(1/(x:ℚ)) := by
      rw [←mul_div_assoc, mul_one,le_div_iff₀ (by positivity)]
      have e := primer x
      have v : x%2*x≤2*T x := by
        by_cases g : x%2=0
        · rw [g];omega
        · rw [show x%2=1 by omega,pow_one] at e
          rw [show x%2=1 by omega]
          omega
      have z := Nat.mul_le_mul_left (3^peso d (T x)) v
      exact_mod_cast (show 3^peso d (T x)*(x%2)*x ≤ 2*2^d*iterar d (T x)
          by linarith only [i,z])
    have g : (bruto (d+1) x:ℚ)+3^peso d (T x)*(x%2:ℕ)=2*(bruto d (T x):ℚ) := by
      exact_mod_cast separa d x
    have v : ColaTreinta.rec (d+1) x=ColaTreinta.rec d (T x)+1/(x:ℚ) := by
      unfold ColaTreinta.rec
      rw [sum_range_succ']
      simp only [iterar]
    rw [v,pow_succ' (2:ℚ),iterar]
    linarith only [h,a,g]

theorem alta (p : Inicial d x) (hx : 0<x) (q : ℕ)
    (al : ∀ i<d, 32^(9280*q) ≤ iterar i x) :
    q*2^d*iterar d x ≤ q*bruto d x + 2^d*iterar d x := by
  have h := mul_le_mul_of_nonneg_left (cota d x hx) (Nat.cast_nonneg (α:=ℚ) q)
  have g := mul_le_mul_of_nonneg_left (pequena p q al)
    (show 0 ≤ (2:ℚ)^d*iterar d x by positivity)
  have z : (q:ℚ)*2^d*iterar d x ≤ q*(bruto d x:ℚ)+2^d*iterar d x := by
    linarith only [h,g]
  exact_mod_cast z

end PrecioCamino
#print axioms PrecioCamino.separa
#print axioms PrecioCamino.alta
