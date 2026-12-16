/- Gasto de las ramas que salen del centro -1. Las masas se expresan en
   unidades de 1/90 y las sumas finitas de pares de pasos llevan factor 16^n. -/
namespace EntradaExterna
set_option maxHeartbeats 3000000

def A (w : Nat) := if w = 3 then 90 else if w = 5 then 414 else 135*w
def C (w : Nat) := 120*w+48
def hijo (w : Nat) := (2*w+1)/3

-- Suma en g = 0, 2, ..., 2(n-1). Cada dos pares el peso se divide por 16.
def huecos (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w => 16^(n+1)*f (hijo w) + huecos f n (4*w)

theorem cota (w : Nat) : A w ≤ 135*w := by
  unfold A
  repeat' first | omega | split

theorem fila (w : Nat) (h : w%3=1) :
    16*(135*hijo w)+C (4*w) = 16*C w := by
  unfold C hijo
  omega

theorem cola (f : Nat → Nat) (hf : ∀ w, 2≤w → f w ≤ A w)
    (n w : Nat) (hw : 2≤w) (h : w%3=1) : huecos f n w ≤ 16^n*C w := by
  induction n generalizing w with
  | zero => simp [huecos]
  | succ n ih =>
    have g := Nat.le_trans (hf (hijo w) (by unfold hijo; omega)) (cota _)
    rw [huecos]
    refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ g) (ih (4*w) (by omega) (by omega))) ?_
    rw [Nat.pow_succ, Nat.mul_assoc, ← Nat.mul_add, fila w h, Nat.mul_assoc]
    exact Nat.le_refl _

theorem par (w : Nat) (hw : 2≤w) (h : w%3=1) :
    16*90+16*A (hijo w)+C (4*w) ≤ 16*A w := by
  unfold A hijo C
  repeat' first | omega | split

theorem impar (w : Nat) (hw : 2≤w) (h : w%3=2) :
    4*90+C (2*w) ≤ 4*A w := by
  unfold A C
  repeat' first | omega | split

theorem positivo (w : Nat) (hw : 2≤w) : 90 ≤ A w := by
  unfold A
  repeat' first | omega | split

-- Valor del nodo más sus hijos truncados. La primera fecha posible se
-- trata aparte si w ≡ 1, para conservar los valores especiales en 3 y 5.
theorem hijosPares (f : Nat → Nat) (hf : ∀ w, 2≤w → f w ≤ A w)
    (n w : Nat) (hw : 2≤w) (h : w%3=1) :
    16^n*90+huecos f n w ≤ 16^n*A w := by
  cases n with
  | zero => simpa [huecos] using positivo w hw
  | succ n =>
    have g := hf (hijo w) (by unfold hijo; omega)
    rw [huecos]
    refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left _ g)
      (cola f hf n (4*w) (by omega) (by omega))) _) ?_
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add, ← Nat.mul_add, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by rw [← Nat.add_assoc]; exact par w hw h)

theorem hijosImpares (f : Nat → Nat) (hf : ∀ w, 2≤w → f w ≤ A w)
    (n w : Nat) (hw : 2≤w) (h : w%3=2) :
    16^n*(4*90)+huecos f n (2*w) ≤ 16^n*(4*A w) := by
  refine Nat.le_trans (Nat.add_le_add_left (cola f hf n (2*w) (by omega) (by omega)) _) ?_
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (impar w hw h)

theorem salida :
    480*(16*A 3+C 16) = 71*90*256 ∧
    200*(3*480+12*71) = 191*5*480 ∧ 191<200 := by decide

theorem margenes : (3:Nat)^5 < 2^8 ∧ (3:Nat)^636 > 2^1008 ∧
    (1000:Nat)^1000 > 2^940*643^643*357^357 ∧
    973*940>914*1000 ∧ 11000+973*643 > 636000 := by decide +kernel

#print axioms cota
#print axioms fila
#print axioms cola
#print axioms hijosPares
#print axioms hijosImpares
#print axioms positivo
#print axioms salida
#print axioms margenes
end EntradaExterna
