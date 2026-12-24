import CodexBAvocetasCuantasClasesHayAUnaDistanciaFijaDelMaximo

/- Codex B · R1671 · Avocetas. Al comenzar una ventana en un empate de peso las fichas de la ventana se calculan con las dos órbitas locales. Sólo hace falta el lugar de la guía. -/
namespace CodexBAvocetasLaCuentaQueSeTransportaAlMoverLosDosOrigenes
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R S U V W X Y Z : ℕ}
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto decide_pesos)
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (Admite gasto total avanza quietas abren activas cierran rango saldo paso aperturas activacion cierre pausas)
open CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas (anterior cargo balance contiene coste_min tope)
open CodexBAvocetasComoIndicarLosCierresInclusoSiQuedaSaldo (citas codigo crece estricta rango_inyectivo dentro cantidad lee)
open CodexBAvocetasDosConjuntosDeIgualTamanoIdentificanElResto (huella recupera reconstruye)
open CodexBAvocetasCuantasPalabrasPuedenGastarComoMaximoK (opciones pares permite cota cuenta)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo Ras piso limite siguiente)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa final_cualquiera)
open CodexBAvocetasLaPerdidaExactaDeUnCambio (diferencia)
open CodexBAvocetasElPrimerDesvioCuestaMasQueLosSiguientes (positiva_dif desglose)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (tres altura)
open CodexBAvocetasLoQueCuestaUnaFichaEnUnidadesDelOrigen (admite menor tercio cobra vale)
open CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores (interna desigual gasta pierde)
open CodexBAvocetasCuantasClasesHayAUnaDistanciaFijaDelMaximo (por_largo economicas frontera)
open CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero (Cuadrado Tramo)
open CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado (distintas)
open CodexBAvocetasComoSeOrdenanDosTrozosDePesoMinimo (Ventana margen)
open CodexBAvocetasUnNumeroEntreCeroYElLargoParaTodaLaVentana (lugar chico iguales)

def ventana (L x y p : ℕ) := ∑i ∈ range L,gasto (p+i) x y
def marca (L x p : ℕ) := lugar L (iterar p x)

theorem gira (h : Ras d x) (u : p+L≤d) : Ventana L x p :=
  fun i t=>h _ (by omega)

theorem traslado (z : Admite d x y) (u : p+L≤d) (e : peso p x=peso p y)
    (t : ∀i≤L,peso i a=peso i (iterar p x)) :
    Admite L a (iterar p y) ∧ total L a (iterar p y)=ventana L x y p := by
  have r (i : ℕ) (l : i≤L) : peso (p+i) x=peso p y+peso i a := by
    rw [CodexBAvocetasElPrecioDeNoCoincidir.suma,e,t i l]
  constructor
  · intro i l
    have g := z (p+i) (by omega)
    rw [r i l,CodexBAvocetasElPrecioDeNoCoincidir.suma] at g
    exact Nat.le_of_add_le_add_left g
  apply sum_congr rfl
  intro i l
  have g := mem_range.mp l
  have f : avanza (p+i) x ↔ avanza i a := by
    unfold avanza
    rw [add_assoc p i 1,r _ g,r i g.le,add_lt_add_iff_left]
  have s : peso (p+i+1) x<peso (p+i+1) y ↔ peso (i+1) a<peso (i+1) (iterar p y) := by
    rw [add_assoc p i 1,r _ g,CodexBAvocetasElPrecioDeNoCoincidir.suma,add_lt_add_iff_left]
  simp only [gasto,f,s]

theorem lee_guia (h : Ras d x) (v : Previa (d+2) y)
    (u : p+L≤d) (t : q+L≤d) (e : peso p x=peso p y) (g : marca L x p=marca L x q) :
    Admite L (iterar q x) (iterar p y) ∧
      total L (iterar q x) (iterar p y)=ventana L x y p := by
  have a : Previa (d+1) y := fun i l=>v i (by omega)
  exact traslado (admite h a) u e (decide_pesos.mp (iguales (gira h t) (gira h u) g.symm))

end CodexBAvocetasLaCuentaQueSeTransportaAlMoverLosDosOrigenes
#print axioms CodexBAvocetasLaCuentaQueSeTransportaAlMoverLosDosOrigenes.gira
#print axioms CodexBAvocetasLaCuentaQueSeTransportaAlMoverLosDosOrigenes.traslado
#print axioms CodexBAvocetasLaCuentaQueSeTransportaAlMoverLosDosOrigenes.lee_guia
