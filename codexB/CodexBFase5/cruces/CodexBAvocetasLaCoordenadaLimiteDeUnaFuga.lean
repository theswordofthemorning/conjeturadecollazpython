import CodexBAvocetasElProductoNormalizadoDePerdices

/- Codex B · R1354 · Avocetas. La coordenada límite existe en toda órbita inyectiva positiva y queda entre el origen y un múltiplo universal. -/
namespace CodexBAvocetasLaCoordenadaLimiteDeUnaFuga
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
open CodexBAvocetasElProductoNormalizadoDePerdices (cota)

noncomputable def punto (n : ℕ) : ℝ := ⨆k, normal n k

theorem acotada (p : 0<n) (v : Libre n) : BddAbove (Set.range (normal n)) := by
  refine ⟨n*Real.exp (79/3),?_⟩
  rintro _ ⟨k,rfl⟩
  exact cota p v k

theorem limite (p : 0<n) (v : Libre n) : Tendsto (normal n) atTop (𝓝 (punto n)) :=
  tendsto_atTop_ciSup (sube n) (acotada p v)

theorem cotas (p : 0<n) (v : Libre n) :
    (n:ℝ)≤punto n ∧ punto n≤n*Real.exp (79/3) := by
  refine ⟨?_,ciSup_le (cota p v)⟩
  exact (base n 0).trans (le_ciSup (acotada p v) 0)

theorem positivo (p : 0<n) (v : Libre n) : 0<punto n :=
  lt_of_lt_of_le (by exact_mod_cast p : 0<(n:ℝ)) (cotas p v).1

end CodexBAvocetasLaCoordenadaLimiteDeUnaFuga
#print axioms CodexBAvocetasLaCoordenadaLimiteDeUnaFuga.acotada
#print axioms CodexBAvocetasLaCoordenadaLimiteDeUnaFuga.limite
#print axioms CodexBAvocetasLaCoordenadaLimiteDeUnaFuga.cotas
#print axioms CodexBAvocetasLaCoordenadaLimiteDeUnaFuga.positivo
