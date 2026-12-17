/- Fórmula exacta para una barrera débil de dos tercios. -/
import DosLadosDensos
namespace BalotaDensa
open CuentaDensa BinomioExcursion
variable {n w A B C D : Nat}

theorem combinar (t : (w+1)*B+w*A=n*A)
    (a : (w+1)*C+2*n*A=(3*w+1)*A)
    (b : (w+2)*D+2*n*B=(3*(w+1)+1)*B) :
    (w+2)*(C+D)+2*(n+1)*(A+B)=(3*(w+1)+1)*(A+B) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos w)
  have u := congrArg (fun x => (w+2)*x) a
  have v := congrArg (fun x => (w+1)*x) b
  grind

theorem exacta (g : 2*n≤3*w+1) :
    (w+1)*buenas n w+2*n*elegir n w=(3*w+1)*elegir n w := by
  induction n generalizing w with
  | zero =>
    cases w with
    | zero => decide
    | succ w => simp [buenas,elegir]
  | succ n ih =>
    cases w with
    | zero => omega
    | succ w =>
      rw [buenas]
      split
      · rw [elegir]
        exact combinar (relacion n w) (ih (by omega)) (ih (by omega))
      rw [Nat.mul_zero,Nat.zero_add,show 2*(n+1)=3*(w+1)+1 by omega]

theorem octavo (g : 32*n≤39*w+7) :
    9*elegir n w≤16*buenas n w := by
  have a := exacta (show 2*n≤3*w+1 by omega)
  have v := Nat.mul_le_mul_right (elegir n w) g
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos w)
  grind

end BalotaDensa
#print axioms BalotaDensa.combinar
#print axioms BalotaDensa.exacta
#print axioms BalotaDensa.octavo
