import CodexBAvocetasLaCopiaMenorDelRecord

/- Codex B · R1336 · Avocetas. La copia menor de un récord tiene como antecesores las copias menores de los récords de sus prefijos. -/
namespace CodexBAvocetasElArbolDeLosIndicesElegidos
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
open CodexBAvocetasTodoPrefijoDeUnRecord (antes prefijo firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Menor Elegida abajo arriba modulo test)

theorem corta_menor (h : Menor d n) (l : j≤d) : Menor j n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  intro x a t
  exact h x (by rw [suma,suma j k n,t,a]) (by rw [sumar,sumar j k n,t])

theorem hereda (h : Elegida d n) (l : j≤d) : Elegida j n :=
  ⟨antes h.1 l,corta_menor h.2 l⟩

theorem raiz (n : ℕ) : Elegida 0 n := by
  constructor
  · intro k l x t
    have : k=0 := by omega
    subst k
    simp only [peso,le_refl]
  intro x _ a
  rw [iterar,iterar] at a
  exact a.ge

theorem arbol (h : Elegida d n) (l : j≤d) : Elegida j (n%2^j) :=
  (test j n).mp (hereda h l)

theorem caracteriza (f : Firma d i w y) :
    Elegida d i ↔ Record d w y ∧ ∀j, Firma d j w y → i≤j := by
  rw [Elegida,principal f]
  refine and_congr_right fun _=>?_
  constructor
  · exact fun h j g=>h _ (g.cuenta.trans f.cuenta.symm) (g.valor.trans f.valor.symm)
  intro h j a t
  by_cases l : j<2^d
  · exact h _ ⟨l,a.trans f.cuenta,t.trans f.valor⟩
  exact f.bajo.le.trans (le_of_not_gt l)

end CodexBAvocetasElArbolDeLosIndicesElegidos
#print axioms CodexBAvocetasElArbolDeLosIndicesElegidos.corta_menor
#print axioms CodexBAvocetasElArbolDeLosIndicesElegidos.hereda
#print axioms CodexBAvocetasElArbolDeLosIndicesElegidos.raiz
#print axioms CodexBAvocetasElArbolDeLosIndicesElegidos.arbol
#print axioms CodexBAvocetasElArbolDeLosIndicesElegidos.caracteriza
