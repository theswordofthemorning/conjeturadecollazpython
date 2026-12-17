/- Evaluación de una función arbitraria de la cantidad de impares
   sobre un período de paridades. -/
import BalanceImpares
namespace SumaBinomial
open Salidas TiempoTecho PalabrasExcursion BinomioExcursion
variable {f : Nat → Nat} {a q h : Nat}

def total (h : Nat) (f : Nat → Nat) :=
  suma (fun j => elegir h j*f j) (h+1)

theorem cola (g : Nat → Nat) (h : Nat) :
    suma g (h+1)=g 0+suma (fun i => g (i+1)) h := by
  induction h with
  | zero => simp [suma]
  | succ h ih => rw [suma,ih]; simp only [suma,Nat.add_assoc]

theorem pascal (h : Nat) (f : Nat → Nat) :
    total (h+1) f=total h f+total h (fun j => f (j+1)) := by
  unfold total
  rw [cola]
  have p (i : Nat) : elegir (h+1) (i+1)*f (i+1) =
      elegir h i*f (i+1)+elegir h (i+1)*f (i+1) := by rw [elegir,Nat.add_mul]
  simp only [p]
  rw [SumaParidades.adicion]
  have b := cola (fun i => elegir h i*f i) (h+1)
  have w : suma (fun i => elegir h i*f i) (h+1+1)=suma (fun i => elegir h i*f i) (h+1) := by
    rw [suma,fuera (by omega : h<h+1),Nat.zero_mul,Nat.add_zero]
  rw [w,cero] at b
  rw [cero]
  omega

theorem periodo (h : Nat) (f : Nat → Nat) (g : q%2=1) (a : Nat) :
    suma (fun i => f (cuenta h (a+q*i))) (2^h)=total h f := by
  induction h generalizing a q f with
  | zero => simp [total,suma,cuenta,elegir]
  | succ h ih =>
    have tramo (d : Nat) (b : d≤1) :
        suma (fun i => f (cuenta (h+1) (a+q*(2*i+d)))) (2^h) =
          if (a+q*d)%2=0 then total h f else total h (fun j => f (j+1)) := by
      by_cases p : (a+q*d)%2=0
      · have y (i : Nat) : cuenta (h+1) (a+q*(2*i+d))=cuenta h (T (a+q*d)+q*i) := by
          have v := ascenso (a:=a) (q:=q) (u:=i) b
          rw [cuenta,show (a+q*(2*i+d))%2=0 by omega,
              show T (a+q*(2*i+d))=T (a+q*d)+q*i by unfold T; split <;> omega,Nat.add_zero]
        simp only [y,if_pos p]
        exact ih f g _
      have y (i : Nat) : cuenta (h+1) (a+q*(2*i+d))=cuenta h (T (a+q*d)+(3*q)*i)+1 := by
        have v := ascenso (a:=a) (q:=q) (u:=i) b
        rw [cuenta,show (a+q*(2*i+d))%2=1 by omega,
            show T (a+q*(2*i+d))=T (a+q*d)+(3*q)*i by
              rw [Nat.mul_assoc]; unfold T; split <;> omega]
      simp only [y,if_neg p]
      exact ih (fun j => f (j+1)) (q:=3*q) (by omega) _
    have p := tramo 0 (by decide)
    simp only [Nat.add_zero,Nat.mul_zero] at p
    rw [Nat.pow_succ',MasaParidades.separar,p,tramo 1 (by decide),pascal]
    split <;> split <;> omega

theorem naturales (h : Nat) (f : Nat → Nat) :
    suma (fun i => f (cuenta h i)) (2^h)=total h f := by
  simpa using periodo h f (q:=1) (by decide) 0

end SumaBinomial
#print axioms SumaBinomial.pascal
#print axioms SumaBinomial.periodo
#print axioms SumaBinomial.naturales
