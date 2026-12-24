import CodexBAvocetasUnaUnicaClaseDeMaximosPorLargo

/- Codex B · R1626 · Avocetas. La distancia entre un peso excesivo y la trayectoria extrema cuesta al menos dos novenos en la suma de los inversos. -/
namespace CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva acota suma estricto)
open CodexBAvocetasLasDosDistanciasAlMayorInverso (arriba abajo posterior anterior)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma inicial conjunto)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)
open CodexBAvocetasSepararDosPalabrasDeParidades (cancela)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo Ras piso limite siguiente una existe)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa domina final_impar final_cualquiera domina_coste)
open CodexBAvocetasUnaUnicaClaseDeMaximosPorLargo (pesos unico clase traslada)

def defectos (d n : ℕ) := (range d).filter (fun j=>minimo j<peso j n)

theorem abajo_min (j : ℕ) : 3^minimo j≤3*2^j := by
  by_cases p : minimo j=0
  · rw [p,pow_zero]
    have : 0<2^j := by positivity
    omega
  have u := Nat.pow_lt_of_lt_clog (b:=3) (x:=2^j)
    (show minimo j-1<minimo j by omega)
  have z : minimo j=minimo j-1+1 := by omega
  conv => lhs; rw [z,pow_succ']
  exact Nat.mul_le_mul_left _ u.le

theorem un_tercio (h : Ras d a) (t : j≤d) : 1≤3*inversa j a := by
  rw [inversa,h j t,←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast abajo_min j

theorem resta (h : Ras d a) (t : j≤d) (l : minimo j<peso j b) :
    2≤9*(inversa j a-inversa j b) := by
  have u : (3:ℚ)*3^peso j a≤3^peso j b := by
    rw [h j t,←pow_succ']
    exact pow_le_pow_right₀ (by norm_num) l
  have v : 3*inversa j b≤ inversa j a := by
    rw [inversa,inversa,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
      mul_comm 3 (2^j:ℚ),mul_assoc]
    exact mul_le_mul_of_nonneg_left u (by positivity)
  linarith only [v,un_tercio h t]

theorem total (h : Ras d a) (v : Previa (d+1) b) :
    2*((defectos d b).card:ℚ)≤
      9*((∑j ∈ range d,inversa j a)-(∑j ∈ range d,inversa j b)) := by
  rw [←sum_sub_distrib,Finset.mul_sum]
  calc
    _ = ∑_j ∈ defectos d b,(2:ℚ) := by simp [mul_comm]
    _ ≤ ∑j ∈ defectos d b,9*(inversa j a-inversa j b) :=
      sum_le_sum fun _ t=>resta h (mem_range.mp (mem_filter.mp t).1).le (mem_filter.mp t).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      fun j t _=>mul_nonneg (by norm_num) (sub_nonneg.mpr (domina h v (mem_range.mp t).le))

end CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo
#print axioms CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo.abajo_min
#print axioms CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo.un_tercio
#print axioms CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo.resta
#print axioms CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo.total
