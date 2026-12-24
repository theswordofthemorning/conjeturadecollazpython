import CodexBAvocetasLaCoordenadaDeCadaVisita

/- Codex B · R1353 · Avocetas. El producto de correcciones de la parte lineal se acota con la suma de recíprocos de la órbita. -/
namespace CodexBAvocetasElProductoNormalizadoDePerdices
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasGanarPorLaPendiente (Domina)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Menor Elegida test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda arbol caracteriza)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasSetentaYNueveParaLosReciprocos (total)
open IgualdadIdentitaria (Identicos identicos_refl identicos_symm identicos_trans)
open CodexBIdentidad (shortcut)
open Finset Filter Topology
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLaCoordenadaDeCadaVisita (escala normal positiva inicio cociente cola base sube)

theorem paso (n : ℕ) : normal n 1≤n+1/3 := by
  have b : 2*T n*3≤(3*n+1)*3^(n%2) := by
    rw [T]
    rcases Nat.mod_two_eq_zero_or_one n with e|e
    · rw [e,pow_zero,mul_one,ite_eq_left rfl]
      omega
    rw [e,pow_one,ite_eq_right (by decide : (1:ℕ)≠0)]
    omega
  have c : (2:ℝ)*T n*3≤(3*n+1)*3^(n%2) := by exact_mod_cast b
  have v : peso 1 n=n%2 := by rw [peso,peso,add_zero]
  have t : iterar 1 n=T n := by rw [iterar,iterar]
  rw [normal,escala,v,t,pow_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

theorem primera (p : 0<n) :
    normal n 1≤n*Real.exp ((1/(n:ℝ))/3) := by
  have v : 0<(n:ℝ) := by exact_mod_cast p
  refine (paso n).trans ?_
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/(n:ℝ)/3)) v.le
  refine le_trans (le_of_eq ?_) h
  field_simp
  ring

theorem producto (p : 0<n) (k : ℕ) :
    normal n k≤n*Real.exp ((∑j∈range k,1/(iterar j n:ℝ))/3) := by
  induction k with
  | zero => simp [inicio]
  | succ k ih =>
    rw [cola,sum_range_succ,add_div,Real.exp_add,←mul_assoc]
    have t := primera (BasesPadres.positivo k n p)
    refine (mul_le_mul_of_nonneg_left t (positiva n k).le).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le

theorem cota (p : 0<n) (v : Libre n) (k : ℕ) :
    normal n k≤n*Real.exp (79/3) :=
  (producto p k).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (total p v k) (by norm_num))) (by positivity))

end CodexBAvocetasElProductoNormalizadoDePerdices
#print axioms CodexBAvocetasElProductoNormalizadoDePerdices.paso
#print axioms CodexBAvocetasElProductoNormalizadoDePerdices.primera
#print axioms CodexBAvocetasElProductoNormalizadoDePerdices.producto
#print axioms CodexBAvocetasElProductoNormalizadoDePerdices.cota
