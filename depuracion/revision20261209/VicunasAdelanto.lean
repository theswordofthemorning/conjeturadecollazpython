import Mathlib.Tactic.Ring

namespace VicunasAdelanto

def T (x : ℕ) := if x%2=0 then x/2 else (3*x+1)/2

-- Una recta representa el valor de la órbita para todo entero q≥0.
abbrev Recta := ℕ × ℕ
def eval (l : Recta) (q : ℕ) := l.1 + l.2*q
def paso (l : Recta) : Recta :=
  (T l.1, if l.1%2=0 then l.2/2 else 3*(l.2/2))

theorem trasladar (x z : ℕ) :
    T (x+2*z) = T x + (if x%2=0 then z else 3*z) := by
  simp only [T, show (x+2*z)%2=x%2 by omega]
  split <;> omega

theorem paso_recta (l : Recta) (q : ℕ) (h : l.2%2=0) :
    T (eval l q) = eval (paso l) q := by
  obtain ⟨v,a⟩ := l
  change a%2=0 at h
  have h2 : a=2*(a/2) := by omega
  change T (v+a*q) = T v + (if v%2=0 then a/2 else 3*(a/2))*q
  conv_lhs => rw [h2, Nat.mul_assoc, trasladar]
  split <;> ring

def comprueba (piso : Recta) : ℕ → Recta → Recta → Bool
  | 0, m, x => decide (piso.1 ≤ m.1 ∧ piso.2 ≤ m.2 ∧ m=x)
  | t+1, m, x =>
    decide (piso.1 ≤ m.1 ∧ piso.2 ≤ m.2 ∧ m.2%2=0 ∧ x.2%2=0) &&
      comprueba piso t (paso m) (paso x)

def encuentroSinDescenso (piso : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, m, x => piso ≤ m ∧ m=x
  | t+1, m, x => piso ≤ m ∧ encuentroSinDescenso piso t (T m) (T x)

theorem correcto (piso : Recta) (t : ℕ) (m x : Recta)
    (h : comprueba piso t m x = true) (q : ℕ) :
    encuentroSinDescenso (eval piso q) t (eval m q) (eval x q) := by
  induction t generalizing m x with
  | zero =>
    simp only [comprueba, decide_eq_true_eq] at h
    exact ⟨Nat.add_le_add h.1 (Nat.mul_le_mul_right q h.2.1), congrArg (fun l => eval l q) h.2.2⟩
  | succ t ih =>
    simp only [comprueba, Bool.and_eq_true, decide_eq_true_eq] at h
    constructor
    · exact Nat.add_le_add h.1.1 (Nat.mul_le_mul_right q h.1.2.1)
    · rw [paso_recta m q h.1.2.2.1, paso_recta x q h.1.2.2.2]
      exact ih _ _ h.2

def certificar (t m x : ℕ) := comprueba (m,9*2^t) t (m,9*2^t) (x,2^t)

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

def m_mas : ℕ := 21721318853294935909586588895675482095
def x_mas : ℕ := 2413479872588326212176287655075053566
theorem valida_mas : certificar 122 m_mas x_mas = true := by decide +kernel
theorem clase_mas (q : ℕ) : encuentroSinDescenso (m_mas+9*2^122*q) 122 (m_mas+9*2^122*q) (x_mas+2^122*q) :=
  correcto _ _ _ _ valida_mas q

def m_menos : ℕ := 13162362570331508471709247141051639914517215364646108474706784585471244619274624952755093742629554779
def x_menos : ℕ := 1462484730036834274634360793450182212724135040516234274967420509496804957697180550306121526958839420
theorem valida_menos : certificar 330 m_menos x_menos = true := by decide +kernel
theorem clase_menos (q : ℕ) : encuentroSinDescenso (m_menos+9*2^330*q) 330 (m_menos+9*2^330*q) (x_menos+2^330*q) :=
  correcto _ _ _ _ valida_menos q

end VicunasAdelanto

#print axioms VicunasAdelanto.clase_mas
#print axioms VicunasAdelanto.clase_menos
