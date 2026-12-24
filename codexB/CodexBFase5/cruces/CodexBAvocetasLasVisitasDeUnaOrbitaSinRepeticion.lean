import CodexBAvocetasCuantasSalidasPuedeTenerUnPiso

/- Codex B · R1349 · Avocetas. La cuenta de imágenes limita las fechas en que una órbita inyectiva cae por debajo de una potencia de dos. -/
namespace CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion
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
open CodexBAvocetasCuantasSalidasPuedeTenerUnPiso (razon imagen)

def Libre (n : ℕ) := Function.Injective (fun j=>iterar j n)

def fechas (n k d : ℕ) : Finset ℕ := (range k).filter fun j=>iterar j n<2^d

theorem visita (v : Libre n) (k d : ℕ) :
    (fechas n k d).card≤(destinos d).card := by
  let f (j : ℕ) := iterar (j+d) n
  apply card_le_card_of_injOn f
  · intro j h
    exact mem_image.mpr ⟨iterar j n,mem_range.mpr (mem_filter.mp h).2,(sumar ..).symm⟩
  intro i _ j _ h
  exact Nat.add_right_cancel (show i+d=j+d from v h)

theorem conteo (v : Libre n) (k d : ℕ) :
    ((fechas n k d).card:ℝ)/2^d≤razon d := by
  rw [div_le_iff₀ (by positivity : (0:ℝ)<2^d),mul_comm]
  exact le_trans (by exact_mod_cast visita v k d) (imagen d)

theorem mas (n k d : ℕ) : fechas n k d⊆fechas n k (d+1) := by
  intro i l
  obtain ⟨a,b⟩ := mem_filter.mp l
  exact mem_filter.mpr ⟨a,b.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ d))⟩

end CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion
#print axioms CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion.visita
#print axioms CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion.conteo
#print axioms CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion.mas
