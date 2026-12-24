import CodexBAvocetasLaVentajaDeUnPesoMenor

/- Codex B · R1338 · Avocetas. Toda trasladada positiva de la copia elegida es ya la menor preimagen dentro del plazo. -/
namespace CodexBAvocetasLasCopiasAltasSonLasMenores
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
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda raiz arbol caracteriza)
open CodexBAvocetasLaVentajaDeUnPesoMenor (pierde)

def Vence (d n : ℕ) := ∀k≤d, ∀x, iterar k x=iterar d n → n≤x

theorem todas (a : i<2^d) (h : Elegida d i) (b : ℕ) (p : 0<b) :
    Vence d (i+2^d*b) := by
  have f : Firma d i (peso d i) (iterar d i) := ⟨a,rfl,rfl⟩
  have r := (principal f).mp h.1
  intro k l x v
  have e := v.trans (baja f b)
  rcases lt_or_ge (peso k x) (peso d i) with t|t
  · exact (pierde f r p l e t).le
  obtain ⟨rfl,m⟩ := tope r.1 l e t
  exact arriba h.2 a b x (by rw [(alzar ..).2,m]) v

theorem precede (h : Vence d n) (l : j≤d) : Vence j n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  intro m a x t
  exact h (m+k) (by omega) x (by rw [sumar,sumar j k n,t])

theorem no_baja (h : Vence d n) (l : j≤d) : n≤ iterar j n :=
  precede h l _ (Nat.zero_le _) _ (by rw [iterar])

theorem copia_menor (h : Vence d n) : Menor d n :=
  fun x _ a=>h d le_rfl x a

end CodexBAvocetasLasCopiasAltasSonLasMenores
#print axioms CodexBAvocetasLasCopiasAltasSonLasMenores.todas
#print axioms CodexBAvocetasLasCopiasAltasSonLasMenores.precede
#print axioms CodexBAvocetasLasCopiasAltasSonLasMenores.no_baja
#print axioms CodexBAvocetasLasCopiasAltasSonLasMenores.copia_menor
