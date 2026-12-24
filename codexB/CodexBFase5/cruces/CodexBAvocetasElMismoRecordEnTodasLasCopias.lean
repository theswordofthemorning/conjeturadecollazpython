import CodexBAvocetasGanarPorLaPendiente

/- Codex B · R1333 · Avocetas. La comparación de multiplicadores equivale al récord y es independiente del cociente alto. -/
namespace CodexBAvocetasElMismoRecordEnTodasLasCopias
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

theorem favorece (f : Firma d i w y) (r : Record d w y) (b : ℕ) :
    Domina d (i+2^d*b) := by
  intro k l x h
  rw [baja f] at h
  rw [(alzar ..).2,f.cuenta]
  exact (producto l).mp (nivel_bajo f r l h).2

theorem obliga (f : Firma d i w y) (v : Domina d (i+2^d*b)) : Record d w y := by
  apply gana f
  apply (umbral ..).mpr
  intro u a
  have t := (cota f a).2
  have c : altura y u≤d := by omega
  obtain ⟨j,g⟩ := (origen f a _).mpr le_rfl
  rw [←(partes a y b).1] at g
  obtain ⟨e,m⟩ := sube g
  have h := v _ c _ (e.trans (baja f b).symm)
  rw [m,(alzar ..).2,f.cuenta] at h
  exact (producto c).mpr h

theorem criterio (f : Firma d i w y) (b : ℕ) :
    Domina d (i+2^d*b) ↔ Record d w y :=
  ⟨obliga f,fun r=>favorece f r b⟩

theorem principal (f : Firma d i w y) : Domina d i ↔ Record d w y := by
  simpa only [mul_zero,add_zero] using criterio f 0

theorem baja_indice (d n : ℕ) : Domina d n ↔ Domina d (n%2^d) := by
  have f := corta d n
  have h := criterio f (n/2^d)
  rwa [Nat.mod_add_div,←principal f] at h

end CodexBAvocetasElMismoRecordEnTodasLasCopias
#print axioms CodexBAvocetasElMismoRecordEnTodasLasCopias.favorece
#print axioms CodexBAvocetasElMismoRecordEnTodasLasCopias.obliga
#print axioms CodexBAvocetasElMismoRecordEnTodasLasCopias.criterio
#print axioms CodexBAvocetasElMismoRecordEnTodasLasCopias.principal
#print axioms CodexBAvocetasElMismoRecordEnTodasLasCopias.baja_indice
