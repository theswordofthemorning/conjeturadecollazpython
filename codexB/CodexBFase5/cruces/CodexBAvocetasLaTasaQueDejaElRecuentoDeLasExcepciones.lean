import CodexBAvocetasCuantoPuedenPagarEnTotalLasVentanasQueSeSolapan

/- Codex B · R1676 · Avocetas. Los gastos forzosos por ventana reducen la tasa del sumando en G/(18·(L+G)). -/
namespace CodexBAvocetasLaTasaQueDejaElRecuentoDeLasExcepciones
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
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
open CodexBAvocetasCuantoPuedenPagarEnTotalLasVentanasQueSeSolapan (corrida recauda techo margen_total)
open CodexBAvocetasLaTasaQueImponeElTamanoDelOrigen (maximo)
open CodexBAvocetasDelCensoDeCuarentaYCuatroALosDosRelojes (recorta)

def divisor (L G : ℕ) := 90000*(L+G)
def cuota (L G h : ℕ) :=
  (13662*(L+G)-5000*G)*h+(135000*(L+G)+5000*techo L G)

theorem pago {x y : ℚ} (s : 1≤B) (l : G≤B) (h : 5000*x<759*d+7500)
    (v : (k:ℚ)≤18*(x-y)) (q : d*G≤B*k+R) :
    ((90000*B:ℕ):ℚ)*y<(((13662*B-5000*G)*d+(135000*B+5000*R):ℕ):ℚ) := by
  have u : (0:ℚ)<B := by exact_mod_cast (show 0<B from s)
  have a : (d:ℚ)*G≤B*k+R := by exact_mod_cast q
  have p := mul_lt_mul_of_pos_left h u
  have r := mul_le_mul_of_nonneg_left v u.le
  rw [Nat.cast_add,Nat.cast_mul (13662*B-5000*G) d,
    Nat.cast_sub (show 5000*G≤13662*B by omega)]
  push_cast
  linarith only [a,p,r]

theorem tasa (c : Cuadrado J) (l : d≤J+2) (p : 1<y) (s : 0<G)
    (t : 3*y+d+1≤2^L) (v : Previa d y) :
    (divisor L G:ℚ)*coste d y<(cuota L G d:ℚ) := by
  have a : 1≤L+G := by omega
  have b : G≤L+G := by omega
  by_cases g : d≤1
  · refine pago a b (maximo v) (k:=0) (by simp) ?_
    have e := Nat.mul_le_mul_right G (show d≤L+2 by omega)
    unfold techo
    omega
  obtain ⟨e,rfl⟩ : ∃e,d=e+2 := ⟨d-2,by omega⟩
  obtain ⟨x,_,h⟩ := hay (e+1)
  exact pago a b (maximo (previa h.1)) (gasta h v)
    (margen_total (recorta c (by omega : e≤J)) p (fun i u=>h.1 i (by omega)) v t G)

theorem entera (c : Cuadrado J) (l : d≤J+2) (p : 1<y) (s : 0<G)
    (t : 3*y+d+1≤2^L) (v : Previa d y) :
    divisor L G*extra d y<cuota L G d*3^peso d y := by
  have a := tasa c l p s t v
  rw [coste,←mul_div_assoc,div_lt_iff₀ (by positivity)] at a
  exact_mod_cast a

end CodexBAvocetasLaTasaQueDejaElRecuentoDeLasExcepciones
#print axioms CodexBAvocetasLaTasaQueDejaElRecuentoDeLasExcepciones.pago
#print axioms CodexBAvocetasLaTasaQueDejaElRecuentoDeLasExcepciones.tasa
#print axioms CodexBAvocetasLaTasaQueDejaElRecuentoDeLasExcepciones.entera
