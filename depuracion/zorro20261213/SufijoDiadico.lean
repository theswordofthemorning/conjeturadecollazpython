/- La palabra se construye desde el final. Se controla cada sufijo y
   una congruencia fija simultáneamente las entradas y el valor final. -/
import DosParesFinales
namespace SufijoDiadico
open Salidas PalabrasExcursion DosParesFinales
variable {d c v x y z k a b : Nat}

inductive Valido : Nat → Nat → Nat → Prop where
  | vacio : Valido 0 0 0
  | paso {c d v e} (h : Valido c d v) (u : e≤1)
      (t : 3^(d+e)≤2^(c+1)) : Valido (c+1) (d+e) (2*v+3^d*e)

theorem impar (d : Nat) : 3^d%2=1 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.pow_succ]; omega

theorem leer {e : Nat} (u : e≤1)
    (h : 3^(d+e)*y+(2*v+3^d*e)=2^(c+1)*z) :
    y%2=e ∧ 3^d*T y+v=2^c*z := by
  have s : 3^d*(3^e*y+e)+2*v=2*(2^c*z) := by
    rw [Nat.pow_add,Nat.pow_succ'] at h
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc 2 (2^c)]
    omega
  have g := congrArg (fun n : Nat => n%2) s
  rw [Nat.add_mod,Nat.mul_mod (3^d),impar,Nat.one_mul] at g
  have p : y%2=e ∧ 3^e*y+e=2*T y := by
    rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
    · simp only [Nat.pow_zero,Nat.one_mul] at *
      unfold T; split <;> omega
    simp only [Nat.pow_one] at *
    unfold T; split <;> omega
  rw [p.2,Nat.mul_left_comm _ 2] at s
  exact ⟨p.1,by omega⟩

theorem realiza (h : Valido c d v)
    (f : 3^d*y+v=2^c*z) (g : b*2^c≤a*3^d) :
    cuenta c y=d ∧ iterar c y=z ∧
    ∀ i, i≤c → b*2^i≤a*3^(cuenta i y) := by
  induction h generalizing a b y with
  | vacio =>
    simp only [Nat.pow_zero,Nat.one_mul,Nat.add_zero,Nat.mul_one] at f g
    simp [f,g,cuenta,iterar]
  | @paso c d v e h u t ih =>
    obtain ⟨p,m⟩ := leer u f
    have l : b≤a := Nat.le_of_mul_le_mul_right
      (Nat.le_trans g (Nat.mul_le_mul_left _ t)) (Nat.pow_pos (by decide : 0<2))
    have n : b*2*2^c≤a*3^e*3^d := by
      rw [Nat.pow_add 3,Nat.pow_succ'] at g
      rw [Nat.mul_assoc,Nat.mul_assoc a,Nat.mul_comm (3^e)]
      exact g
    obtain ⟨r,s,w⟩ := ih m n
    refine ⟨by rw [cuenta,r,p],s,?_⟩
    intro i q
    cases i with
    | zero => simpa [cuenta] using l
    | succ i =>
      rw [cuenta,p,Nat.pow_add 3,Nat.pow_succ',Nat.mul_comm (3^_) (3^e),
        ← Nat.mul_assoc,← Nat.mul_assoc a]
      exact w i (by omega)

theorem unir (b : Firme k x) (h : Valido c d v)
    (p : 2^(c+2) ∣ 3^d*iterar k x+v)
    (g : 2^(k+c)≤3^(cuenta k x+d)) :
    Firme (k+c) x ∧ cuenta (k+c) x=cuenta k x+d ∧ 4 ∣ iterar (k+c) x := by
  obtain ⟨z,t⟩ := p
  rw [Nat.pow_add,Nat.mul_assoc] at t
  rw [Nat.pow_add,Nat.pow_add 3] at g
  obtain ⟨s,l,f⟩ := realiza h t g
  refine ⟨?_,by rw [ContraccionParidades.suma,s],⟨z,by rw [sumar,l]⟩⟩
  intro i u
  by_cases r : i≤k
  · exact b i r
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k≤i)
  rw [ContraccionParidades.suma,Nat.pow_add,Nat.pow_add 3]
  exact f j (by omega)

theorem caer (b : Firme k x) (h : Valido c d v)
    (p : 2^(c+2) ∣ 3^d*iterar k x+v)
    (g : 2^(k+c)≤3^(cuenta k x+d)) (t : 3^(cuenta k x+d)≤3*2^(k+c))
    (u : 3*(k+c)<x) : Primera x (k+c+1) ∨ Primera x (k+c+2) := by
  obtain ⟨f,r,s⟩ := unir b h p g
  exact primera f (by rwa [r]) s u

end SufijoDiadico
#print axioms SufijoDiadico.leer
#print axioms SufijoDiadico.realiza
#print axioms SufijoDiadico.unir
#print axioms SufijoDiadico.caer
