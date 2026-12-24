import CodexBAvocetasLasDosRazonesDeLaImagen

/- Codex B · R1348 · Avocetas. Se suman las estimaciones de ambos lados del corte con una constante para cada una. -/
namespace CodexBAvocetasCuantasSalidasPuedeTenerUnPiso
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaSumaSegunElPesoBinario (indice valor dos)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasGanarPorLaPendiente (Domina)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Menor Elegida test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda arbol caracteriza)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasDosSumandosParaLaImagen (pesadas destinos corte todos)
open CodexBAvocetasLasDosRazonesDeLaImagen (poco alto)

theorem muchas (d : ℕ) : (pesadas d).card*51^d≤2^d*50^d := by
  have b : ∀i∈pesadas d, 5^d*51^d≤2^d*50^d*indice 3 2 d i :=
    fun i g=>alto (mem_filter.mp g).2 (pocos d i)
  have a := sum_le_sum b
  rw [sum_const,smul_eq_mul,←Finset.mul_sum] at a
  have c : (∑i∈pesadas d, indice 3 2 d i)≤5^d := by
    rw [←todos]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _=>Nat.zero_le _)
  have h := a.trans (Nat.mul_le_mul_left _ c)
  rw [mul_comm (5^d),←mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

noncomputable def razon (d : ℕ) : ℝ := (29/30:ℝ)^d+(50/51:ℝ)^d

theorem real (h : a*b^d≤2^d*c^d) (p : 0<b) :
    (a:ℝ)≤2^d*((c:ℝ)/b)^d := by
  rw [div_pow,←mul_div_assoc,le_div_iff₀ (by positivity)]
  exact_mod_cast h

theorem imagen (d : ℕ) :
    ((destinos d).card:ℝ)≤2^d*razon d := by
  have b : (3^(3*d/5):ℝ)≤2^d*(29/30:ℝ)^d := by
    simpa using real (poco d) (by decide)
  have a : ((pesadas d).card:ℝ)≤2^d*(50/51:ℝ)^d := by
    simpa using real (muchas d) (by decide)
  rw [razon,mul_add]
  exact le_trans (by exact_mod_cast corte d :
    ((destinos d).card:ℝ)≤(3:ℝ)^(3*d/5)+(pesadas d).card) (add_le_add b a)

end CodexBAvocetasCuantasSalidasPuedeTenerUnPiso
#print axioms CodexBAvocetasCuantasSalidasPuedeTenerUnPiso.muchas
#print axioms CodexBAvocetasCuantasSalidasPuedeTenerUnPiso.real
#print axioms CodexBAvocetasCuantasSalidasPuedeTenerUnPiso.imagen
