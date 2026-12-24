import CodexBAvocetasContarLasVentanasParaCadaPagoPosible

/- Codex B · R1675 · Avocetas. Al sumar todos los pagos locales una ficha del origen se usa a lo sumo L veces en el interior y G veces en el inicio. -/
namespace CodexBAvocetasCuantoPuedenPagarEnTotalLasVentanasQueSeSolapan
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
open CodexBAvocetasLasVentanasQueEmpiezanEnUnEmpateDePeso (precio_local fase grupo indice ancho datos empata max_pausas etapa)
open CodexBAvocetasUnLimitePorCadaLugarDeLaGuia (en_grupo sin_duplicados uno)
open CodexBAvocetasContarLasVentanasParaCadaPagoPosible (escasos reserva faltante niveles)

theorem corrida (f : ℕ→ℕ) (t : i+m≤d) :
    (∑j ∈ range m,f (i+j))≤∑j ∈ range d,f j := by
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono t))
  rw [sum_range_add]
  exact Nat.le_add_left _ _

theorem recauda (L G d x y : ℕ) :
    (∑j ∈ range (d-L),precio_local L G x y j)≤(L+G)*total d x y := by
  by_cases z : d<L
  · simp [Nat.sub_eq_zero_of_le z.le]
  have a (i : ℕ) (l : i ∈ range L) :
      (∑j ∈ range (d-L),gasto (j+1+i) x y)≤total d x y := by
    have := mem_range.mp l
    have r := corrida (fun j=>gasto j x y) (show i+1+(d-L)≤d by omega)
    exact le_trans (le_of_eq (sum_congr rfl (fun j _=>by rw [show j+1+i=i+1+j by omega]))) r
  have b : (∑j ∈ range (d-L),gasto j x y)≤total d x y :=
    sum_le_sum_of_subset (range_mono (Nat.sub_le _ _))
  unfold precio_local ventana
  rw [sum_add_distrib,sum_comm,←mul_sum,add_mul]
  exact Nat.add_le_add (by simpa using sum_le_sum a) (Nat.mul_le_mul_left _ b)

def techo (L G : ℕ) := (L+2)*G+reserva L G

theorem margen_total (c : Cuadrado d) (p : 1<y) (h : Ras d x) (v : Previa (d+2) y)
    (t : 3*y+(d+2)+1≤2^L) (G : ℕ) :
    (d+2)*G≤(L+G)*total d x y+techo L G := by
  have u := niveles c p h v t G
  have a := recauda L G d x y
  have r := Nat.mul_le_mul_right G (show d+2≤(d-L)+(L+2) by omega)
  rw [add_mul (d-L) (L+2) G] at r
  unfold techo
  omega

end CodexBAvocetasCuantoPuedenPagarEnTotalLasVentanasQueSeSolapan
#print axioms CodexBAvocetasCuantoPuedenPagarEnTotalLasVentanasQueSeSolapan.corrida
#print axioms CodexBAvocetasCuantoPuedenPagarEnTotalLasVentanasQueSeSolapan.recauda
#print axioms CodexBAvocetasCuantoPuedenPagarEnTotalLasVentanasQueSeSolapan.margen_total
