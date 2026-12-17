/- Suma de los pesos del binomio y cota inferior del término máximo. -/
import BinomioExcursion
namespace MasaExcursion
open BinomioExcursion
variable {l w k : Nat}

theorem paso (l w : Nat) : masa (l+1) (w+1)=masa l w+3*masa l (w+1) := by
  unfold masa
  rw [elegir,Nat.add_sub_add_right,Nat.add_mul]
  by_cases p : w<l
  · rw [show l-w=l-(w+1)+1 by omega,Nat.pow_succ',Nat.mul_left_comm (elegir l (w+1)) 3]
  rw [fuera (by omega : l<w+1)]
  simp

def suma (l : Nat) : Nat → Nat
  | 0 => masa l 0
  | w+1 => suma l w + masa l (w+1)

theorem siguiente (l w : Nat) :
    suma (l+1) (w+1)=suma l w+3*suma l (w+1) := by
  induction w with
  | zero =>
    have h : masa (l+1) 0=3*masa l 0 := by
      unfold masa
      rw [cero,cero,Nat.sub_zero,Nat.sub_zero,Nat.pow_succ']
      simp
    simp only [suma,paso,h]
    omega
  | succ w ih =>
    rw [suma,ih,paso]
    simp only [suma]
    omega

theorem total (l : Nat) : suma l l=4^l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have h : masa l (l+1)=0 := by
      unfold masa; rw [fuera (by omega),Nat.zero_mul]
    have z : suma l (l+1)=suma l l := by rw [suma,h,Nat.add_zero]
    rw [siguiente,z,ih,Nat.pow_succ]
    omega

theorem acota (g : l=4*k) (b : w≤l) : suma l w≤(w+1)*masa l k := by
  induction w with
  | zero => rw [suma,Nat.one_mul]; exact maximo g b
  | succ w ih =>
    have := ih (by omega)
    have := maximo g b
    rw [suma,Nat.succ_mul (w+1)]
    omega

theorem inferior (g : l=4*k) :
    4^l≤(l+1)*(elegir l k*3^(l-k)) := by
  rw [← total]
  exact acota g (Nat.le_refl _)

end MasaExcursion
#print axioms MasaExcursion.total
#print axioms MasaExcursion.inferior
