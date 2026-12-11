import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CapacidadesCigarras

theorem inv_raiz (x : ℝ) (hx : 0 ≤ x) (h : 2*x^2 = 1) :
    (707/1000 : ℝ) ≤ x ∧ x ≤ 708/1000 := by constructor <;> nlinarith

theorem raiz_tres_medios (x : ℝ) (hx : 0 ≤ x) (h : 2*x^2 = 3) :
    (1224/1000 : ℝ) ≤ x ∧ x ≤ 1225/1000 := by constructor <;> nlinarith

theorem ramas_suaves (q p : ℝ)
    (hq₀ : 707/1000 ≤ q) (hq₁ : q ≤ 708/1000)
    (hp₀ : 1224/1000 ≤ p) (hp₁ : p ≤ 1225/1000) :
    ((9/10)*q + (10/9)*p)/2 ≤ 1 ∧
    -(1/20) ≤ ((10/9)*((2/3)*p)-(9/10)*(2*q))/8 ∧
    ((10/9)*((2/3)*p)-(9/10)*(2*q))/8 ≤ 0 ∧
    (q+p)/2 ≤ 97/100 := by
  constructor <;> try linarith
  constructor <;> try linarith
  constructor <;> linarith

theorem coste_fuente :
    (9/10 : ℚ)*(1/20)*2 + (((9/10)^2)/18+1/2)/8 < 1/6 := by norm_num

theorem deriva_lejos (v : ℝ) (h : 54000 ≤ v^2) (hv : 0 ≤ v) :
    1 + ((16/25)*v+19)/64 ≤ v/64 := by
  have hv' : 231 ≤ v := by nlinarith
  linarith

theorem brecha (m b w : ℝ) (hb : 1+(w+m)/2 ≤ b) (hw : (b+m)/2 ≤ w) :
    m+4/3 ≤ b ∧ m+2/3 ≤ w := by constructor <;> linarith

theorem cuatro_retornos (m a b c : ℝ) (h1 : m = c/2) (h2 : c = (a+b)/2) :
    4*m = a+b := by linarith

theorem primer_paso_forzoso (m l y p : ℝ) (hm : m < l) (hp : p ≤ 1/2)
    (hy : l ≤ y) : m < y-(l-m)*p := by
  have h : 0 ≤ (l-m)*(1/2-p) := mul_nonneg (sub_nonneg.mpr hm.le) (sub_nonneg.mpr hp)
  nlinarith

theorem redondeos (a b : ℕ) :
    2*((a+b)/2) ≤ a+b ∧ a+b ≤ 2*((a+b+1)/2) := by omega

theorem contraccion_salidas (v g : ℝ) (hv : 0 ≤ v) (hg : g ≤ 28+v/64) :
    g-1+((16/25)*v+19)/560 ≤ (28/29)*(g+v/560) := by linarith

theorem convolucion_coeficiente :
    (28 : ℚ) + 169/64 + (50/3)/64 = 5933/192 := by norm_num

end CapacidadesCigarras

#print axioms CapacidadesCigarras.inv_raiz
#print axioms CapacidadesCigarras.raiz_tres_medios
#print axioms CapacidadesCigarras.ramas_suaves
#print axioms CapacidadesCigarras.coste_fuente
#print axioms CapacidadesCigarras.deriva_lejos
#print axioms CapacidadesCigarras.brecha
#print axioms CapacidadesCigarras.cuatro_retornos
#print axioms CapacidadesCigarras.primer_paso_forzoso
#print axioms CapacidadesCigarras.redondeos

#print axioms CapacidadesCigarras.contraccion_salidas
#print axioms CapacidadesCigarras.convolucion_coeficiente
