/- Dos relojes se alinean al primer cruce de una pendiente.
   El entero bajo una traslación negativa evoluciona por T en negativos. -/
namespace RelojesEntrantes

theorem cruce (x y d : Nat) (g : 6*d<5*x)
    (e : y=2*x ∨ 3*y=2*x) (f : 5*y≤6*d) :
    4*d<5*y ∧ 3*y=2*x := by omega

theorem positivo (x M q : Nat) (a : 0<M) (c : 0<q)
    (r : M≤q) : 20*q≤21*q-M ∧ (21*q-M)+1≤21*q ∧
      (x+1)*q - M + 1 ≤ (x+1)*q := by
  rw [Nat.add_mul, Nat.one_mul]
  omega

-- Para z = C-m con C par, escribir T z = C' - m'.
theorem quitar (z C m : Nat) (h : z+m=C) (v : C%2=0) :
    (z%2=m%2) ∧
    (if z%2=0 then z/2 else (3*z+1)/2) +
    (if m%2=0 then m/2 else (3*m-1)/2) =
    (if z%2=0 then C/2 else 3*(C/2)) := by
  split <;> split <;> omega

def paso (m : Nat) := if m%2=0 then m/2 else (3*m-1)/2

theorem valor (m : Nat) (h : 0<m) :
    1≤paso m ∧ 2*paso m≤3*m ∧
    (m%2=0 → m=2*paso m) ∧
    (m%2=1 → m≤paso m ∧ 2*(paso m-1)=3*(m-1)) := by
  unfold paso
  split <;> omega

def opuesto (m : Nat) : Nat → Nat
  | 0 => m
  | l+1 => opuesto (paso m) l

def pares (m : Nat) : Nat → Nat
  | 0 => 0
  | l+1 => pares (paso m) l + (if m%2=0 then 1 else 0)

theorem siUno {l m : Nat} (p : 0<m) (c : opuesto m l=1) :
    m≤2^pares m l := by
  induction l generalizing m with
  | zero =>
    simp only [opuesto] at c
    simp [pares,c]
  | succ l ih =>
    have v := valor m p
    have r := ih v.1 c
    rw [pares]
    split
    · rw [Nat.pow_succ]
      have := v.2.2.1 (by assumption)
      omega
    simp only [Nat.add_zero]
    have := v.2.2.2 (by omega)
    omega

theorem presupuesto : 2^3<3^2 ∧ 3^5<2^8 ∧ 3^7*2^5 < 5^7 ∧
    8^35 < 5^35 * 2^24 ∧ 5*3>6*2 := by decide +kernel

#print axioms cruce
#print axioms positivo
#print axioms quitar
#print axioms valor
#print axioms siUno
#print axioms presupuesto
end RelojesEntrantes
