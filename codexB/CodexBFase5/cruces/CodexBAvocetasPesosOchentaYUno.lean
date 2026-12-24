import CodexBAvocetasMasa

/- Codex B · R689 · Avocetas. Dos certificados enteros se comprueban en 243 restos por signo. Los múltiplos de tres reciben peso cero. -/
namespace CodexBAvocetasPesosOchentaYUno
open CodexBAvocetasDosArboles
open CodexBAvocetasMasa
set_option maxHeartbeats 4500000

def bajos : List ℕ :=
  [0, 4325, 1784, 0, 2358, 3783, 0, 4840, 3116,
   0, 5000, 2097, 0, 2455, 2975, 0, 4118, 3529,
   0, 3407, 1944, 0, 2771, 2550, 0, 4621, 3244,
   0, 3931, 1789, 0, 2412, 3421, 0, 4664, 3125,
   0, 4759, 2048, 0, 2569, 3272, 0, 4213, 3662,
   0, 3370, 1857, 0, 2670, 2578, 0, 4287, 3497,
   0, 4775, 1825, 0, 2365, 3601, 0, 4727, 3188,
   0, 4521, 2021, 0, 2646, 3613, 0, 4130, 3577,
   0, 3550, 2002, 0, 2707, 2686, 0, 4487, 3395]

def altos : List ℕ :=
  [0, 4514, 1413, 0, 1921, 3609, 0, 4551, 2611,
   0, 4905, 1813, 0, 1947, 2577, 0, 3548, 3179,
   0, 3244, 1665, 0, 2464, 2094, 0, 4463, 2646,
   0, 3502, 1512, 0, 2040, 2830, 0, 4320, 2792,
   0, 4592, 1992, 0, 2263, 3321, 0, 3768, 3349,
   0, 2846, 1432, 0, 2339, 2387, 0, 3595, 3284,
   0, 4721, 1501, 0, 2055, 3379, 0, 5000, 2772,
   0, 3846, 1721, 0, 2416, 3474, 0, 3795, 3679,
   0, 3258, 1778, 0, 2707, 2397, 0, 4181, 3076]

def residuo (s : Bool) (y : ℕ) := if s then (81-y%81)%81 else y%81
def bajo (s : Bool) (y : ℕ) := (bajos[residuo s y]?).getD 0
def alto (s : Bool) (y : ℕ) := (altos[residuo s y]?).getD 0

def Valido (s : Bool) (y : ℕ) :=
  33*bajo s y≤25*paso s (bajo s) y ∧ 25*paso s (alto s) y≤34*alto s y ∧
  (if y%3=0 then bajo s y=0 ∧ alto s y=0 else
    1784≤bajo s y ∧ bajo s y≤5000 ∧ 1413≤alto s y ∧ alto s y≤5000)

instance (s : Bool) (y : ℕ) : Decidable (Valido s y) := by unfold Valido;infer_instance

theorem refleja : ∀ y<243, Valido false y := by decide +kernel
theorem clasico : ∀ y<243, Valido true y := by decide +kernel

theorem reducido (s : Bool) (y : ℕ) : residuo s (y%243)=residuo s y := by
  unfold residuo
  rw [show y%243%81=y%81 by omega]

theorem repite (s : Bool) (y : ℕ) : Valido s y := by
  have g : Valido s (y%243) := by
    cases s
    · exact refleja _ (by omega)
    exact clasico _ (by omega)
  have a : acepta s (y%243) ↔ acepta s y := by unfold acepta;rw [show y%243%3=y%3 by omega]
  have b : residuo s (2*(y%243))=residuo s (2*y) := by
    unfold residuo
    rw [show (2*(y%243))%81=2*y%81 by omega]
  have u : acepta s y → residuo s (impar s (y%243))=residuo s (impar s y) := by
    intro t
    unfold residuo impar
    unfold acepta at t
    cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] at * <;> omega
  by_cases t : acepta s y
  · simpa only [Valido,paso,bajo,alto,reducido,a,ite_eq_left t,b,u t,
      show y%243%3=y%3 by omega] using g
  simpa only [Valido,paso,bajo,alto,reducido,a,ite_eq_right t,b,
    show y%243%3=y%3 by omega] using g

end CodexBAvocetasPesosOchentaYUno
#print axioms CodexBAvocetasPesosOchentaYUno.refleja
#print axioms CodexBAvocetasPesosOchentaYUno.clasico
#print axioms CodexBAvocetasPesosOchentaYUno.reducido
#print axioms CodexBAvocetasPesosOchentaYUno.repite
