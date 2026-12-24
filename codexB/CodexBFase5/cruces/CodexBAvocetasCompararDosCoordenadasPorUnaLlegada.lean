import CodexBAvocetasLaCoordenadaLimiteDeUnaFuga

/- Codex B · R1355 · Avocetas. En dos órbitas con cola común basta comparar los multiplicadores hasta una coincidencia. -/
namespace CodexBAvocetasCompararDosCoordenadasPorUnaLlegada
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
open CodexBAvocetasLaCoordenadaLimiteDeUnaFuga (punto limite cotas positivo)

theorem hereda (v : Libre n) (t : Identicos x n) : Libre x := by
  obtain ⟨j,k,e⟩ := (shortcut ..).mp t
  intro a b h
  change iterar a x=iterar b x at h
  have c : iterar (k+a) n=iterar (k+b) n := by
    rw [sumar,sumar k b,←e,←sumar,←sumar,add_comm j a,add_comm j b,sumar,sumar b j,h]
  exact Nat.add_left_cancel (show k+a=k+b from v c)

theorem misma (p : 0<n) (v : Libre n) (a : 0<x)
    (h : iterar k x=iterar d n) :
    punto x*escala n d=punto n*escala x k := by
  have w := hereda v ((shortcut ..).mpr ⟨k,d,h⟩)
  have b := ((tendsto_add_atTop_iff_nat k).mpr (limite a w)).mul_const (escala n d)
  have c := ((tendsto_add_atTop_iff_nat d).mpr (limite p v)).mul_const (escala x k)
  apply tendsto_nhds_unique b
  refine c.congr' (Eventually.of_forall fun j=>?_)
  dsimp only
  rw [add_comm j d,add_comm j k,cola,cola,h]
  ring

theorem compara (p : 0<n) (v : Libre n) (a : 0<x)
    (h : iterar k x=iterar d n) :
    punto n≤punto x ↔ 2^d*3^peso k x≤2^k*3^peso d n := by
  have c := misma p v a h
  rw [←mul_le_mul_iff_left₀ (positiva n d),c, mul_le_mul_iff_right₀ (positivo p v)]
  rw [escala,escala,div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast

end CodexBAvocetasCompararDosCoordenadasPorUnaLlegada
#print axioms CodexBAvocetasCompararDosCoordenadasPorUnaLlegada.hereda
#print axioms CodexBAvocetasCompararDosCoordenadasPorUnaLlegada.misma
#print axioms CodexBAvocetasCompararDosCoordenadasPorUnaLlegada.compara
