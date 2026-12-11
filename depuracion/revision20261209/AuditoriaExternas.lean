import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace AuditoriaExternas

/-- Coeficientes enteros de Leen, ventana 4, en orden de residuo módulo 81. -/
def valores : Array Int := #[0, 1596567, 2098712, 0, 1506438, 1841202, 0, 1004292, 2008584,
  0, 2343348, 1596567, 0, 2600858, 1506438, 0, 592275, 2201717,
  0, 1506438, 2845494, 0, 2098712, 592275, 0, 502146, 3103004,
  0, 2008584, 1699571, 0, 1094421, 1094421, 0, 193133, 1197425,
  0, 2098712, 2008584, 0, 2845494, 1094421, 0, 1339056, 2600858,
  0, 1094421, 2098712, 0, 1699571, 1004292, 0, 90129, 2098712,
  0, 1197425, 2510730, 0, 695279, 1596567, 0, 592275, 1596567,
  0, 1596567, 1506438, 0, 1596567, 695279, 0, 1094421, 3012876,
  0, 1004292, 2600858, 0, 2510730, 502146, 0, 0, 3347639]

def politica : List Nat := [2, 8, 17, 20, 26, 29, 35, 44, 53, 56, 62, 65, 71, 74, 80]

def margen (p : Int) (s : Nat) : Int :=
  let impar := politica.contains s
  let b := ((2*s-1)/3)%27
  let suma := if impar then valores[b]! + valores[b+27]! + valores[b+54]!
              else 3*valores[(2*s)%81]!
  (if impar then 3*1000000*1000000 else 0) - 3*1000000*p + 1000000*(suma-3*valores[s]!)

def legal (s : Nat) : Bool :=
  let b := ((2*s-1)/3)%27
  if politica.contains s then (s%9 == 2 || s%9 == 8) && b%3 != 0
  else s%3 == 0 || (2*s%81)%3 != 0

set_option maxRecDepth 10000 in
theorem ventana_cuatro :
    ((List.range 81).all legal = true) ∧
    ((List.range 81).all (fun s => s%3 == 0 || decide (60000000 ≤ margen 502125 s)) = true) ∧
    margen 502125 1 = 60000000 ∧
    margen 503146 1 = -3003000000 := by decide

private theorem cota_coeficiente (θ a c : ℝ) (hi : 1/θ ≤ a) (ha : 0 ≤ a-1)
    (hc : 0 ≤ c) (hr : (a-1)*0.6931471808 < c*(1.0986122885-0.6931471808)) :
    (1/θ-1) / (Real.log (3/2) / Real.log 2) < c := by
  have h₂ := Real.log_two_lt_d9
  have h₃ := Real.log_three_gt_d9
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < Real.log 3 - Real.log 2 := by linarith
  rw [Real.log_div (by norm_num) (by norm_num)]
  apply (div_lt_iff₀ (div_pos hd hpos)).2
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ hpos).2
  calc
    (1/θ - 1) * Real.log 2 ≤ (a-1)*Real.log 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    _ ≤ (a-1)*0.6931471808 := mul_le_mul_of_nonneg_left h₂.le ha
    _ < _ := hr
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hc

/-- El umbral de la ventana 20 aparece como hipótesis explícita. -/
theorem redondeo_peor_raiz (θ : ℝ) (hθ : (567427:ℝ)/1000000 ≤ θ) :
    (1/θ-1) / (Real.log (3/2) / Real.log 2) < (1303231:ℝ)/1000000 := by
  have hp : 0 < θ := by linarith
  apply cota_coeficiente θ (1000000/567427) _
  · exact (div_le_iff₀ hp).2 (by linarith)
  all_goals norm_num

theorem redondeo_ventana_16 (θ : ℝ) (hθ : (561240:ℝ)/1000000 ≤ θ) :
    (1/θ-1) / (Real.log (3/2) / Real.log 2) < (1336443:ℝ)/1000000 := by
  have hp : 0 < θ := by linarith
  apply cota_coeficiente θ (1000000/561240) _
  · exact (div_le_iff₀ hp).2 (by linarith)
  all_goals norm_num

/-- Control de los residuos de Barina. Se lee la palabra desde la imagen
    y se detiene en su primera expansión, sin permitir más de b impares. -/
def cruce : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, numerador, denominador => numerador > denominador
  | n+1, b, x, num, den =>
      num > den || cruce n b (2*x) num (2*den) ||
        (b != 0 && x%3 == 2 && cruce n (b-1) ((2*x-1)/3) (3*num) (2*den))

def cuenta (b : Nat) : Nat :=
  ((List.range (3^b)).filter fun r => cruce ((3^b).log2) b (r+1) 1 1).length

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem criba_barina : [1,2,3,4,5,6].map cuenta = [1,4,12,37,111,335] := by decide

/-- Una cota relativa uniforme por clase se conserva al sumar clases,
    aunque la masa total retenida sea pequeña. -/
theorem union_de_clases {ι : Type*} (clases : Finset ι) (peso aciertos : ι → ℝ)
    (p ε : ℝ) (h : ∀ i ∈ clases, |aciertos i - p*peso i| ≤ ε*peso i) :
    |(∑ i ∈ clases, aciertos i) - p*(∑ i ∈ clases, peso i)| ≤ ε*(∑ i ∈ clases, peso i) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

/-- Paso de truncaciones al límite, expresado en frecuencias reales.
    El control de visitas tardías y el censo de cada plazo son hipótesis separadas. -/
def converge (f : Nat → ℝ) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ n ≥ N, |f n - d| ≤ ε

theorem quitar_plazo (f d : Nat → ℝ) (censo : Nat → Nat → ℝ) (p : ℝ)
    (hfin : ∀ l, converge (censo l) (d l)) (hlim : converge d p)
    (hcola : ∀ ε : ℝ, 0 < ε → ∃ L : Nat, ∀ l ≥ L,
      ∃ N : Nat, ∀ n ≥ N, |f n - censo l n| ≤ ε) : converge f p := by
  intro ε hε
  have hpos : 0 < ε / 3 := by linarith
  obtain ⟨L₀, hd⟩ := hlim (ε/3) hpos
  obtain ⟨L₁, ht⟩ := hcola (ε/3) hpos
  let l := max L₀ L₁
  obtain ⟨N₀, hc⟩ := hfin l (ε/3) hpos
  obtain ⟨N₁, hf⟩ := ht l (le_max_right _ _)
  refine ⟨max N₀ N₁, ?_⟩
  intro n hn
  have h₀ := hc n (le_trans (le_max_left _ _) hn)
  have h₁ := hf n (le_trans (le_max_right _ _) hn)
  have h₂ := hd l (le_max_left _ _)
  have a := abs_sub_le (f n) (censo l n) (d l)
  have b := abs_sub_le (f n) (d l) p
  linarith

theorem intervalo_weaver :
    (206331440:ℚ)/387420489 < 532578/1000000 ∧
    (526112386727:ℚ)/10^12 < 529829/1000000 := by norm_num

end AuditoriaExternas

#print axioms AuditoriaExternas.ventana_cuatro
#print axioms AuditoriaExternas.redondeo_peor_raiz
#print axioms AuditoriaExternas.criba_barina
#print axioms AuditoriaExternas.union_de_clases

#print axioms AuditoriaExternas.quitar_plazo
#print axioms AuditoriaExternas.intervalo_weaver

#print axioms AuditoriaExternas.redondeo_ventana_16
