import Mathlib.Tactic.Ring

namespace TernaVicunas

abbrev Etiqueta := ℕ × ℕ

def paso (p : Etiqueta) : Etiqueta :=
  if p.1 % 2 = 0 then (p.1 / 2, p.2) else ((3 * p.1 + 1) / 2, p.2 + 1)

theorem paso_par (k s : ℕ) : paso (2*k,s) = (k,s) := by
  simp [paso]
theorem paso_impar (k s : ℕ) : paso (2*k+1,s) = (3*k+2,s+1) := by
  simp [paso]
  omega

def cuatro (p : Etiqueta) := paso (paso (paso (paso p)))

theorem centro (x : ℕ) : cuatro (16*x,0) = (x,0) := by
  simp only [cuatro, show 16*x = 2*(2*(2*(2*x))) by ring, paso_par]

theorem menos (k : ℕ) : cuatro (16*k+12,0) = (9*k+8,2) := by
  have a : 16*k+12 = 2*(2*(2*(2*k+1)+1)) := by ring
  have b : 3*(2*k+1)+2 = 2*(3*k+2)+1 := by ring
  simp only [cuatro, a, paso_par, paso_impar, b]
  congr 1; omega

theorem mas (x : ℕ) : cuatro (16*x+1,0) = (9*x+1,2) := by
  have a : 16*x+1 = 2*(8*x)+1 := by ring
  have b : 3*(8*x)+2 = 2*(2*(6*x)+1) := by ring
  have c : 3*(6*x)+2 = 2*(9*x+1) := by ring
  simp only [cuatro, a, paso_par, paso_impar, b, c]

def ind (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

theorem particiones {α : Type*} [DecidableEq α] (x m p : α) :
    let d := ind (x ≠ m ∧ x ≠ p ∧ m ≠ p)
    let fm := ind (x ≠ m)
    let fp := ind (x ≠ p)
    let f2 := ind (m ≠ p)
    2*ind (x = p ∧ x ≠ m) = f2-d+fm-fp ∧
    2*ind (x = m ∧ x ≠ p) = f2-d-fm+fp ∧
    2*ind (x ≠ m ∧ x ≠ p) = fm+fp-f2+d ∧
    2*ind (x ≠ m ∨ x ≠ p) = fm+fp+f2-d := by
  dsimp only
  by_cases h : x = m <;> by_cases j : x = p <;> by_cases k : m = p <;>
    simp_all [ind]

def atajo (x : ℕ) := (paso (x,0)).1
theorem par (k : ℕ) : atajo (2*k) = k := by simp [atajo,paso_par]
theorem impar (k : ℕ) : atajo (2*k+1) = 3*k+2 := by simp [atajo,paso_impar]

theorem predecesora (k : ℕ) :
    let a := 64*k+7
    a < 81*k+10 ∧ atajo (atajo (atajo (atajo (atajo (atajo a))))) = 81*k+10 := by
  dsimp only
  constructor
  · omega
  · rw [show 64*k+7 = 2*(32*k+3)+1 by ring, impar,
        show 3*(32*k+3)+2 = 2*(48*k+5)+1 by ring, impar,
        show 3*(48*k+5)+2 = 2*(72*k+8)+1 by ring, impar,
        show 3*(72*k+8)+2 = 2*(108*k+13) by ring, par,
        show 108*k+13 = 2*(54*k+6)+1 by ring, impar,
        show 3*(54*k+6)+2 = 2*(81*k+10) by ring, par]

/-- Si dos rectas enteras de distinta pendiente se encuentran en q,
el parámetro no supera la máxima diferencia de sus ordenadas iniciales. -/
theorem borde_aislado (v w a b q H : ℕ) (hv : v ≤ H) (hw : w ≤ H)
    (hab : a ≠ b) (h : v+a*q = w+b*q) : q ≤ H := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hle := Nat.mul_le_mul_right q (show a+1 ≤ b by omega)
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  · have hle := Nat.mul_le_mul_right q (show b+1 ≤ a by omega)
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega

end TernaVicunas

#print axioms TernaVicunas.paso_par
#print axioms TernaVicunas.paso_impar
#print axioms TernaVicunas.centro
#print axioms TernaVicunas.menos
#print axioms TernaVicunas.mas
#print axioms TernaVicunas.particiones

#print axioms TernaVicunas.predecesora

#print axioms TernaVicunas.borde_aislado
