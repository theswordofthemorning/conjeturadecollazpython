/- A lo sumo la mitad de impares en cualquier prefijo del regreso.
   La diferencia de dos binomiales evita divisiones en la recurrencia. -/
import CoberturaPrecio
namespace BalotaRegreso
open BinomioExcursion
variable {k l : Nat}

def buenas : Nat → Nat → Nat
  | 0,l => elegir 0 l
  | _+1,0 => 1
  | k+1,l+1 => if 2*(l+1)≤k+1 then buenas k l+buenas k (l+1) else 0

theorem vacia (k : Nat) : buenas k 0=1 := by cases k <;> rfl

theorem exacta (u : 2*(l+1)≤k+1) :
    buenas k (l+1)+elegir k l=elegir k (l+1) := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    rw [buenas]
    split
    · have a := ih (l:=l) (by omega)
      rw [show elegir (k+1) (l+1)=elegir k l+elegir k (l+1) from rfl]
      cases l with
      | zero => simp only [vacia,cero] at *; omega
      | succ l =>
        have b := ih (l:=l) (by omega)
        rw [elegir]
        omega
    rw [Nat.zero_add]
    have a := MasaBinomial.simetria (show l≤k+1 by omega)
    rw [show k+1-l=l+1 by omega] at a
    exact a.symm

theorem cuarto (u : 7*l≤3*(k+1)) : elegir k l≤4*buenas k l := by
  cases l with
  | zero => rw [cero,vacia]; omega
  | succ l =>
    have a := exacta (l:=l) (k:=k) (by omega)
    have b := relacion k l
    have c := Nat.mul_le_mul_right (elegir k l) u
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<l+1)
    have d := congrArg (fun v => (l+1)*v) a
    rw [Nat.mul_comm (l+1) (4*_),Nat.mul_assoc,Nat.mul_comm _ (l+1)]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at b c d ⊢
    omega

end BalotaRegreso
#print axioms BalotaRegreso.exacta
#print axioms BalotaRegreso.cuarto
