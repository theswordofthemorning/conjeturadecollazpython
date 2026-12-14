/- Suma de las diferencias elegidas al reunir de dos en dos. -/
import Std

namespace PresupuestoPotencia

def carga (m : Nat) := 2*m-3

theorem paso {m a b g e B : Nat} (hm : 2≤m) (hg : (m-1)*g≤a)
    (he : m*e≤g+m*B) (hb : b≤a+g+e) :
    g+carga (m-1)*b≤carga m*a+2*(m*B) := by
  by_cases h : m=2
  · subst m
    simp [carga] at hg ⊢
    omega
  have hi : 3≤m := by omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hi
  subst m
  rw [show 3+n-1=2+n by omega, Nat.add_mul] at hg
  have hc := Nat.mul_le_mul_left (carga (3+n-1)) hb
  rw [show carga (3+n-1)=1+2*n by unfold carga; omega,
      Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul] at hc
  rw [show carga (3+n-1)=1+2*n by unfold carga; omega,
      show carga (3+n)=3+2*n by unfold carga; omega]
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at hc he ⊢
  omega

/-- Una etapa reduce en uno el número de etiquetas.
    a y b son las amplitudes antes y después. s suma los saltos restantes. -/
inductive Plan (B : Nat) : Nat → Nat → Nat → Prop
  | fin (a : Nat) : Plan B 1 a 0
  | juntar {m a b g e s : Nat} (hm : 2≤m) (hg : (m-1)*g≤a)
      (he : m*e≤g+m*B) (hb : b≤a+g+e) (resto : Plan B (m-1) b s) :
      Plan B m a (g+s)

theorem total {m a s B : Nat} (h : Plan B m a s) :
    s≤carga m*a+2*(m*(m*B)) := by
  induction h with
  | fin => omega
  | @juntar m a b g e s hm hg he hb _ ih =>
    have hu := paso hm hg he hb
    have ht := Nat.mul_le_mul_left (m-1) (Nat.mul_le_mul_right B (Nat.sub_le m 1))
    have hl : (m-1)*(m*B)+m*B=m*(m*B) := by
      rw [←Nat.succ_mul,show (m-1).succ=m by omega]
    omega

#print axioms paso
#print axioms total
end PresupuestoPotencia
