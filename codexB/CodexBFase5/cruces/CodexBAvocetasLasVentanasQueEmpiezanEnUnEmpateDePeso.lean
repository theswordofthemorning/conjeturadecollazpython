import CodexBAvocetasLaCuentaQueSeTransportaAlMoverLosDosOrigenes

/- Codex B · R1672 · Avocetas. Una marca de la guía agrupa todas las ventanas que comparten su lista local de pesos mínimos. La penalización del primer paso selecciona inicios en empate. -/
namespace CodexBAvocetasLasVentanasQueEmpiezanEnUnEmpateDePeso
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
open CodexBAvocetasLaCuentaQueSeTransportaAlMoverLosDosOrigenes (ventana marca gira traslado lee_guia)

def precio_local (L G x y j : ℕ) := ventana L x y (j+1)+G*gasto j x y
def fase (L x j : ℕ) := marca L x (j+1)
def grupo (d L G x y k : ℕ) :=
  (range (d-L)).filter fun j=>precio_local L G x y j≤k
def indice (d L G x y k r : ℕ) :=
  (grupo d L G x y k).filter fun j=>fase L x j=r
def ancho (L : ℕ) := L+1-minimo L

theorem datos (u : j ∈ grupo d L G x y k) :
    j+1+L≤d ∧ precio_local L G x y j≤k := by
  obtain ⟨h,l⟩ := mem_filter.mp u
  have t := mem_range.mp h
  exact ⟨by omega,l⟩

theorem empata (h : Ras d x) (v : Previa (d+2) y)
    (r : k<G) (u : j ∈ grupo d L G x y k) :
    peso (j+1) x=peso (j+1) y ∧ ventana L x y (j+1)≤k := by
  obtain ⟨a,b⟩ := datos u
  unfold precio_local at b
  have l := admite h (show Previa (d+1) y from fun i t=>v i (by omega)) (j+1) (by omega)
  refine ⟨l.antisymm (le_of_not_gt fun z=>?_),by omega⟩
  have t : 0<gasto j x y := by
    rw [gasto,ite_eq_left z]
    split <;> decide
  have s := Nat.le_mul_of_pos_right G t
  omega

theorem max_pausas (h : Ras d x) (t : p+L≤d) :
    (quietas L (iterar p x)).card≤ancho L := by
  have a := pausas L (iterar p x)
  have b := (margen (gira h t) le_rfl).2
  unfold ancho
  omega

theorem etapa (h : Ras d x) (u : j ∈ grupo d L G x y k) :
    fase L x j≤L :=
  chico (gira h (datos u).1)

end CodexBAvocetasLasVentanasQueEmpiezanEnUnEmpateDePeso
#print axioms CodexBAvocetasLasVentanasQueEmpiezanEnUnEmpateDePeso.datos
#print axioms CodexBAvocetasLasVentanasQueEmpiezanEnUnEmpateDePeso.empata
#print axioms CodexBAvocetasLasVentanasQueEmpiezanEnUnEmpateDePeso.max_pausas
#print axioms CodexBAvocetasLasVentanasQueEmpiezanEnUnEmpateDePeso.etapa
