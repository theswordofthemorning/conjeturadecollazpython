import CodexBAvocetasSetentaYNueveParaLosReciprocos

/- Codex B · R1352 · Avocetas. El valor de Perdices tras quitar el multiplicador es creciente y se compone al cortar el recorrido. -/
namespace CodexBAvocetasLaCoordenadaDeCadaVisita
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

noncomputable def escala (n d : ℕ) : ℝ := 2^d/3^peso d n
noncomputable def normal (n d : ℕ) : ℝ := escala n d*iterar d n

theorem positiva (n d : ℕ) : 0<escala n d := by unfold escala; positivity

theorem inicio (n : ℕ) : normal n 0=n := by
  simp [normal,escala,peso,iterar]

theorem cociente (n a b : ℕ) :
    escala n (a+b)=escala n a*escala (iterar a n) b := by
  rw [escala,escala,escala,suma,pow_add,pow_add,div_mul_div_comm]

theorem cola (n a b : ℕ) :
    normal n (a+b)=escala n a*normal (iterar a n) b := by
  rw [normal,normal,cociente,sumar,mul_assoc]

theorem base (n d : ℕ) : (n:ℝ)≤normal n d := by
  have h : 3^peso d n*n≤2^d*iterar d n := by
    rw [identidad]
    exact Nat.le_add_right ..
  rw [normal,escala,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast h

theorem sube (n : ℕ) : Monotone (normal n) := by
  intro i j l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [cola]
  exact mul_le_mul_of_nonneg_left (base _ _) (positiva ..).le

end CodexBAvocetasLaCoordenadaDeCadaVisita
#print axioms CodexBAvocetasLaCoordenadaDeCadaVisita.positiva
#print axioms CodexBAvocetasLaCoordenadaDeCadaVisita.inicio
#print axioms CodexBAvocetasLaCoordenadaDeCadaVisita.cociente
#print axioms CodexBAvocetasLaCoordenadaDeCadaVisita.cola
#print axioms CodexBAvocetasLaCoordenadaDeCadaVisita.base
#print axioms CodexBAvocetasLaCoordenadaDeCadaVisita.sube
