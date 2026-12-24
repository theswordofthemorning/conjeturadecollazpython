import CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo

/- Codex B · R1624 · Avocetas. Para alcanzar el máximo con prefijos previos firmes se sigue el mínimo hasta la penúltima fecha y después se elige impar. -/
namespace CodexBAvocetasElUltimoPasoQueHaceMayorElSumando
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

def Extrema (d n : ℕ) := Ras d n ∧ iterar d n%2=1

theorem hay (d : ℕ) : ∃n<2^(d+1),Extrema d n := by
  obtain ⟨x,_,v⟩ := existe d
  refine ⟨junta d 1 x 1,(arma ..).1,fun j t=>(inicial t ..).trans (v j t),?_⟩
  simpa using (arma d 1 x 1).2.2

theorem previa (h : Ras d n) : Previa (d+1) n := by
  intro j t
  rw [h j (by omega)]
  exact piso j

theorem domina (h : Ras d a) (v : Previa (d+1) b) (t : j≤d) :
    inversa j b≤ inversa j a := by
  rw [inversa,inversa,h j t]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (limite v (by omega)))

theorem final_impar (h : iterar d n%2=1) :
    3*inversa (d+1) n=2*inversa d n := by
  rw [inversa,inversa,partes,h,pow_succ,pow_succ]
  field_simp

theorem final_cualquiera (d n : ℕ) :
    2*inversa d n≤3*inversa (d+1) n := by
  rcases Nat.mod_two_eq_zero_or_one (iterar d n) with h|h
  · rw [inversa,inversa,partes,h,add_zero,pow_succ]
    have t := positiva d n
    unfold inversa at t
    rw [show (2:ℚ)^d*2/3^peso d n=2*(2^d/3^peso d n) by ring]
    linarith
  exact (final_impar h).symm.le

theorem domina_coste (h : Extrema d a) (v : Previa (d+1) b) :
    coste (d+1) b≤coste (d+1) a := by
  have p := sum_le_sum (s:=range d) (fun _ z=>domina h.1 v (mem_range.mp z).le)
  have l := suma (d+1) b
  have u := suma (d+1) a
  rw [sum_range_succ] at l u
  linarith only [p,l,u,domina h.1 v le_rfl,final_impar h.2,final_cualquiera d b]

end CodexBAvocetasElUltimoPasoQueHaceMayorElSumando
#print axioms CodexBAvocetasElUltimoPasoQueHaceMayorElSumando.hay
#print axioms CodexBAvocetasElUltimoPasoQueHaceMayorElSumando.previa
#print axioms CodexBAvocetasElUltimoPasoQueHaceMayorElSumando.domina
#print axioms CodexBAvocetasElUltimoPasoQueHaceMayorElSumando.final_impar
#print axioms CodexBAvocetasElUltimoPasoQueHaceMayorElSumando.final_cualquiera
#print axioms CodexBAvocetasElUltimoPasoQueHaceMayorElSumando.domina_coste
