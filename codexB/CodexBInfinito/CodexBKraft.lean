/- Codex B. Coste de primeras entradas en 3^i/2^l > a/b.
   m es el mínimo de impares aún necesario. Escala a*a*12^n. -/
namespace CodexBKraft

def cruce : Nat → Nat → Nat → Nat → Nat
  | 0,a,b,m => if a<b then (if m=0 then a*a else 0) else b*b
  | n+1,a,b,m => if a<b then (if m=0 then a*a*12^(n+1) else 0)
    else 3*cruce n (2*a) b m+cruce n (2*a) (3*b) (m-1)

theorem paso (n a b m : Nat) (h : b≤a) :
    cruce (n+1) a b m =
      3*cruce n (2*a) b m + cruce n (2*a) (3*b) (m-1) := by
  rw [cruce,ite_eq_right (Nat.not_lt_of_ge h)]

theorem limite (n a b m : Nat) :
    cruce n a b m ≤ b*b*12^n := by
  induction n generalizing a b m with
  | zero =>
    rw [cruce,Nat.pow_zero,Nat.mul_one]
    split
    next h =>
      split
      · exact Nat.mul_le_mul (Nat.le_of_lt h) (Nat.le_of_lt h)
      exact Nat.zero_le _
    exact Nat.le_refl _
  | succ n ih =>
    rcases Nat.lt_or_ge a b with h|h
    · rw [cruce,ite_eq_left h]
      split
      · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_of_lt h) (Nat.le_of_lt h))
      exact Nat.zero_le _
    rw [paso n a b m h]
    have e:= ih (2*a) b m
    have o:= ih (2*a) (3*b) (m-1)
    have r : 3*b*(3*b)*12^n = 3*3*(b*b*12^n) := by ac_rfl
    rw [r] at o
    rw [Nat.pow_succ,←Nat.mul_assoc]
    omega

theorem pasoCero (a b m : Nat) (h : b≤a) : cruce 0 a b m=b*b := by
  rw [cruce,ite_eq_right (Nat.not_lt_of_ge h)]

theorem alcanza (n a b m : Nat) (h : a<b) :
    cruce n a b m = if m=0 then a*a*12^n else 0 := by
  cases n <;> simp only [cruce,ite_eq_left h,Nat.pow_zero,Nat.mul_one]

/-- Aumentar la profundidad calculada sólo puede reducir el coste. -/
theorem refina (n a b m : Nat) :
    cruce (n+1) a b m ≤ 12*cruce n a b m := by
  induction n generalizing a b m with
  | zero =>
    rcases Nat.lt_or_ge a b with h|h
    · rw [cruce,cruce,ite_eq_left h,ite_eq_left h]
      split <;> omega
    have q:=limite (0+1) a b m
    rw [pasoCero a b m h]
    omega
  | succ n ih =>
    rcases Nat.lt_or_ge a b with h|h
    · rw [alcanza (n+1+1) a b m h,alcanza (n+1) a b m h,Nat.pow_succ 12 (n+1),
          ←Nat.mul_assoc]
      split <;> omega
    rw [paso (n+1) a b m h,paso n a b m h]
    have :=ih (2*a) b m
    have :=ih (2*a) (3*b) (m-1)
    omega

#print axioms limite
#print axioms refina
end CodexBKraft
