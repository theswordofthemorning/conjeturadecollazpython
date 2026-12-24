import CodexBAvocetasUnLimitePorCadaLugarDeLaGuia

/- Codex B · R1674 · Avocetas. La suma de todos los topes de recuento mide cuánto puede faltar al cobro de una cantidad fija por ventana. -/
namespace CodexBAvocetasContarLasVentanasParaCadaPagoPosible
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

theorem escasos (c : Cuadrado d) (p : 1<y) (h : Ras d x) (v : Previa (d+2) y)
    (t : 3*y+(d+2)+1≤2^L) (u : k<G) :
    (grupo d L G x y k).card≤(L+1)*opciones (ancho L) k := by
  have a : grupo d L G x y k ⊆ (range (L+1)).biUnion (indice d L G x y k) := by
    intro i e
    exact mem_biUnion.mpr ⟨fase L x i,mem_range.mpr (Nat.lt_succ_of_le (etapa h e)),
      mem_filter.mpr ⟨e,rfl⟩⟩
  refine (card_le_card a).trans (card_biUnion_le.trans ?_)
  simpa using sum_le_sum (s:=range (L+1)) (fun i _=>uno c p h v t u i)

def reserva (L G : ℕ) := (L+1)*∑k ∈ range G,opciones (ancho L) k

theorem faltante (f : ℕ→ℕ) (m G : ℕ) :
    m*G≤(∑i ∈ range m,f i)+∑k ∈ range G,((range m).filter fun i=>f i≤k).card := by
  have a (i : ℕ) : G≤f i+∑k ∈ range G,if f i≤k then 1 else 0 := by
    have e : (range G).filter (fun k=>f i≤k)=Ico (f i) G := by
      ext j
      simp only [mem_filter,mem_range,mem_Ico,and_comm]
    rw [←sum_filter,e,sum_const,Nat.card_Ico,smul_eq_mul,mul_one]
    omega
  have h := sum_le_sum (s:=range m) (fun i _=>a i)
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,sum_comm (s:=range m)] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  exact sum_le_sum fun k _=>by rw [←sum_filter,sum_const,smul_eq_mul,mul_one]

theorem niveles (c : Cuadrado d) (p : 1<y) (h : Ras d x) (v : Previa (d+2) y)
    (t : 3*y+(d+2)+1≤2^L) (G : ℕ) :
    (d-L)*G≤(∑j ∈ range (d-L),precio_local L G x y j)+reserva L G := by
  refine (faltante (precio_local L G x y) (d-L) G).trans (Nat.add_le_add_left ?_ _)
  rw [reserva,mul_sum]
  exact sum_le_sum fun _ a=>escasos c p h v t (mem_range.mp a)

end CodexBAvocetasContarLasVentanasParaCadaPagoPosible
#print axioms CodexBAvocetasContarLasVentanasParaCadaPagoPosible.escasos
#print axioms CodexBAvocetasContarLasVentanasParaCadaPagoPosible.faltante
#print axioms CodexBAvocetasContarLasVentanasParaCadaPagoPosible.niveles
