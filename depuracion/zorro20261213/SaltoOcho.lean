/- El intervalo [704/89,8) no contiene productos de los tres
   factores de desplazamiento. Las multiplicaciones se hacen en Nat. -/
import DesplazarHuella
namespace SaltoOcho
open DesplazarHuella

theorem crece {d e : Nat} (p : Cambio d e) : d≤e := by
  induction p with
  | fin => exact Nat.le_refl _
  | paso _ h ih => omega

def examinar : Nat → Nat → Nat → Nat → Bool
  | 0,_,b,c => decide (c≤b)
  | n+1,a,b,c => decide (c≤b) ||
    (decide (b<a) && examinar n a (2*b) c && examinar n (3*a) (4*b) (3*c) &&
      examinar n (2*a) (3*b) (2*c))

theorem correcto {n d e a b c : Nat} (p : Cambio d e) (h : examinar n a b c=true)
    (g : a*d≤b*e) : c*d≤b*e := by
  induction n generalizing a b c e with
  | zero =>
    have t : c≤b := by simpa [examinar] using h
    exact Nat.mul_le_mul t (crece p)
  | succ n ih =>
    simp only [examinar,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with t|⟨⟨⟨t,k⟩,q⟩,w⟩
    · exact Nat.mul_le_mul t (crece p)
    cases p with
    | fin =>
      by_cases z : d=0
      · simp [z]
      exact False.elim (Nat.not_lt_of_ge g (Nat.mul_lt_mul_of_pos_right t (by omega)))
    | @paso y e l v =>
      rcases v with rfl|r|r
      · rw [Nat.mul_left_comm,← Nat.mul_assoc] at g ⊢
        exact ih l k g
      · have u := congrArg (fun x => b*x) r
        simp only [Nat.mul_left_comm b 3,Nat.mul_left_comm b 4] at u
        have z := ih l q (by rw [Nat.mul_assoc,Nat.mul_assoc]; omega)
        rw [Nat.mul_assoc,Nat.mul_assoc] at z
        omega
      have u := congrArg (fun x => b*x) r
      simp only [Nat.mul_left_comm b 2,Nat.mul_left_comm b 3] at u
      have z := ih l w (by rw [Nat.mul_assoc,Nat.mul_assoc]; omega)
      rw [Nat.mul_assoc,Nat.mul_assoc] at z
      omega

theorem ocho {d e : Nat} (p : Cambio d e) (g : 704*d≤89*e) : 8*d≤e := by
  have := correcto p (by decide +kernel : examinar 8 704 89 712=true) g
  omega

#print axioms correcto
#print axioms ocho
end SaltoOcho
