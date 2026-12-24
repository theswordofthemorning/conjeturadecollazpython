import CodexBAvocetasLasDosRazonesRestantes

/- Codex B · R766 · Avocetas. Cuatro términos en progresión. Un prefijo múltiplo de cuatro deja fuera a los otros tres cuando el paso es impar. -/
namespace CodexBAvocetasCuatroEnProgresion
open CodexBAvocetasUnaSolaPotenciaDeDos (Razon)
open CodexBAvocetasLasDosRazonesRestantes (cortas sin_tres)

def punto (a h p : ℕ) := a+h*p
def Cuatro (p q r s : ℕ) := p≤3 ∧ q≤3 ∧ r<s ∧ s≤3 ∧ p≠q ∧ p≠r ∧ p≠s ∧ q≠r ∧ q≠s

variable {a h p q r s : ℕ}

theorem distancia (x : p≤3) (y : q≤3) (z : p≠q) (a h : ℕ) :
    punto a h p=punto a h q+h ∨ punto a h p=punto a h q+2*h ∨
    punto a h p=punto a h q+3*h ∨ punto a h q=punto a h p+h ∨
    punto a h q=punto a h p+2*h ∨ punto a h q=punto a h p+3*h := by
  unfold punto
  interval_cases p <;> interval_cases q <;> omega

theorem otras (x : p≤3) (y : q≤3) (z : p≠q) (u : ¬2∣h) (e : 4∣punto a h p) :
    ¬4∣punto a h q := by
  have := distancia x y z a h
  omega

theorem tercio (x : q≤3) (y : s≤3) (z : q≠s) (u : ¬3∣h) (e : 3∣punto a h q)
    (f : 0<q) (g : 0<s) : ¬3∣punto a h s := by
  unfold punto at *
  interval_cases q <;> interval_cases s <;> omega

theorem ultimos (x : 0<a) (y : a<h) (a₀ : 0<r) (b : r<s) (c : s≤3)
    (e : ¬4∣punto a h r) (f : ¬4∣punto a h s) (v : Razon (punto a h r) (punto a h s)) :
    False := by
  have l : punto a h r<punto a h s ∧ punto a h s<3*punto a h r := by
    unfold punto
    interval_cases s <;> interval_cases r <;> omega
  have t := cortas e f v l.1 l.2
  unfold punto at t
  interval_cases s <;> interval_cases r <;> omega

theorem cero (y : a<h) (l : 0<s) (e : ¬4∣punto a h 0)
    (f : ¬4∣punto a h s) (v : Razon (punto a h 0) (punto a h s))
    (t : ¬3∣punto a h s) : False := by
  have w := sin_tres e f v t
  have b := Nat.le_mul_of_pos_right h l
  unfold punto at w
  omega

end CodexBAvocetasCuatroEnProgresion
#print axioms CodexBAvocetasCuatroEnProgresion.distancia
#print axioms CodexBAvocetasCuatroEnProgresion.otras
#print axioms CodexBAvocetasCuatroEnProgresion.tercio
#print axioms CodexBAvocetasCuatroEnProgresion.ultimos
#print axioms CodexBAvocetasCuatroEnProgresion.cero
