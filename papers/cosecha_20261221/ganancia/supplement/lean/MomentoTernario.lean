/- D=1+B−A es no negativo. D(D−A) conserva su esperanza
   bajo la ley auxiliar. Los dos términos se suman por separado. -/
import CompensaTernaria
namespace MomentoTernario

abbrev Regla := Nat → Nat → Nat → Bool
abbrev Valor := Nat → Nat → Nat

def evaluar (p : Regla) (f : Valor) : Nat → Nat → Nat → Nat → Nat
  | 0,a,d,_ => f a d
  | h+1,a,d,l =>
    if p a d l then 16^(h+1)*f a d
    else evaluar p f h a (2*d+a) (2*l)+3*evaluar p f h (3*a) (2*d) (2*l)

def cuadrado : Valor := fun _ d => d*d
def mixto : Valor := fun a d => a*d

theorem paso (a d : Nat) :
    cuadrado a (2*d+a)+3*cuadrado (3*a) (2*d)+16*mixto a d =
    mixto a (2*d+a)+3*mixto (3*a) (2*d)+16*cuadrado a d := by
  unfold cuadrado mixto
  grind

theorem identidad (p : Regla) (h a d l : Nat) :
    evaluar p cuadrado h a d l+16^h*mixto a d =
    evaluar p mixto h a d l+16^h*cuadrado a d := by
  induction h generalizing a d l with
  | zero => simp [evaluar,Nat.add_comm]
  | succ h ih =>
    simp only [evaluar]
    split
    · omega
    have u := ih a (2*d+a) (2*l)
    have v := ih (3*a) (2*d) (2*l)
    have w := congrArg (fun z => 16^h*z) (paso a d)
    rw [Nat.pow_succ']
    simp only [Nat.mul_assoc,Nat.mul_add,Nat.mul_left_comm (16^h) 16,
      Nat.mul_left_comm (16^h) 3] at w ⊢
    omega

theorem raiz (p : Regla) (h : Nat) :
    evaluar p cuadrado h 1 0 1=evaluar p mixto h 1 0 1 := by
  simpa [cuadrado,mixto] using identidad p h 1 0 1

theorem decrece {a d e l : Nat} (p : 2*a≤3*l) (v : d≤e) :
    4*a*e+6*l*d+4*d*d≤4*a*d+6*l*e+4*e*e := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le v
  have w := Nat.mul_le_mul_right t p
  have g := Nat.mul_le_mul v v
  simp only [Nat.mul_assoc] at w ⊢
  rw [Nat.mul_add a d t,Nat.mul_add l d t]
  omega

end MomentoTernario
#print axioms MomentoTernario.paso
#print axioms MomentoTernario.identidad
#print axioms MomentoTernario.raiz
#print axioms MomentoTernario.decrece
