import CodexBAvocetasElMismoRecordEnTodasLasCopias

/- Codex B · R1334 · Avocetas. Cambiar el tramo inicial por una llegada mejor también mejoraría la palabra completa. -/
namespace CodexBAvocetasTodoPrefijoDeUnRecord
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite ancho)
open CodexBAvocetasTrasladarLaParejaAlta (baja)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva estreno)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLaVentanaDeLasCopias (valor)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)
open CodexBAvocetasLosDosCocientesDeUnaVisita (inversa sube divide corta)
open CodexBAvocetasElPesoDeUnAntecesorInterior (tope)
open CodexBAvocetasLosCocientesDeLasCuatroRamas (partes)
open CodexBAvocetasLaPrimeraAlturaDeCadaResto (altura origen inicio)
open CodexBAvocetasElPrecioDeCadaPesoMenor (cota)
open CodexBAvocetasElMaximoDeLasAlturasTernarias (nivel pico domina umbral extremos)
open CodexBAvocetasElMaximoEnLaAlturaDelResto (estreno_resto)
open CodexBAvocetasElResponsableTambienEsPregunta (Record)
open CodexBAvocetasUnMaximoSinEmpates (unidad no_iguales)
open CodexBAvocetasCuantoCuestaBorrarUnPrefijoDePesos (piso)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasGanarPorLaPendiente (Domina gana producto nivel_bajo)
open CodexBAvocetasElMismoRecordEnTodasLasCopias (favorece obliga criterio principal baja_indice)

theorem antes (h : Domina d n) (l : j≤d) : Domina j n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  intro m a x g
  have v := h (m+k) (by omega) x (by rw [sumar,g,sumar j])
  rw [pow_add,pow_add,suma,suma j,g,pow_add,pow_add] at v
  have b : 2^j*3^peso m x*(2^k*3^peso k (iterar j n))≤
      2^m*3^peso j n*(2^k*3^peso k (iterar j n)) := by
    convert v using 1 <;> ring
  exact Nat.le_of_mul_le_mul_right b (by positivity)

theorem prefijo (f : Firma d i w y) (r : Record d w y) (l : j≤d) :
    Record j (peso j i) (iterar j (i%2^j)) :=
  (principal (corta j i)).mp ((baja_indice j i).mp (antes ((principal f).mpr r) l))

theorem firme (h : Domina d n) :
    CodexBAvocetasEmpezarDespuesDelMinimo.Firme d n := by
  intro j l
  have b := antes h l 0 (Nat.zero_le _) (iterar j n) (by rw [iterar])
  simpa only [peso,pow_zero,one_mul,mul_one] using b

end CodexBAvocetasTodoPrefijoDeUnRecord
#print axioms CodexBAvocetasTodoPrefijoDeUnRecord.antes
#print axioms CodexBAvocetasTodoPrefijoDeUnRecord.prefijo
#print axioms CodexBAvocetasTodoPrefijoDeUnRecord.firme
