import CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores

/- Codex B · R1670 · Avocetas. Para cualquier distancia prefijada las clases próximas al máximo se cuentan con una cota polinómica en el largo. -/
namespace CodexBAvocetasCuantasClasesHayAUnaDistanciaFijaDelMaximo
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

theorem por_largo {s : Finset ℕ} (p : (quietas d x).card≤P)
    (h : ∀y ∈ s, y<2^(d+2) ∧ Admite d x y ∧ total d x y≤K) :
    s.card≤opciones P K*4 := by
  have f : ((pares d x K) ×ˢ range 4).card≤opciones P K*4 := by
    rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ (cota p K)
  refine le_trans (card_le_card_of_injOn (fun y=>(huella d x y,y/2^d)) ?_ ?_) f
  · intro i t
    obtain ⟨l,a,b⟩ := h i t
    refine mem_product.mpr ⟨permite a b,mem_range.mpr ?_⟩
    rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm]
    rw [pow_add] at l
    exact l
  intro i u j v e
  obtain ⟨_,a,b⟩ := h i u
  obtain ⟨_,c,f⟩ := h j v
  obtain ⟨m,q⟩ := Prod.mk.inj e
  have w : i%2^d=j%2^d := reconstruye a c m
  have r := Nat.mod_add_div i (2^d)
  rw [w,q,Nat.mod_add_div] at r
  exact r.symm

noncomputable def economicas (d x K : ℕ) : Finset ℕ := by
  classical
  exact (range (2^(d+2))).filter fun y=>
    Previa (d+2) y ∧ 18*(coste (d+2) x-coste (d+2) y)≤(K:ℚ)+1

theorem frontera (h : Extrema (d+1) x) (K : ℕ) :
    (economicas d x K).card≤opciones (d-minimo d) K*4 := by
  classical
  have p := pausas d x
  rw [h.1 d (by omega)] at p
  refine por_largo (x:=x) (d:=d) (by omega) ?_
  intro y t
  obtain ⟨l,v,u⟩ := mem_filter.mp t
  exact ⟨mem_range.mp l,anterior (admite h.1 v),le_of_not_gt fun g=>(pierde h v g).not_ge u⟩

end CodexBAvocetasCuantasClasesHayAUnaDistanciaFijaDelMaximo
#print axioms CodexBAvocetasCuantasClasesHayAUnaDistanciaFijaDelMaximo.por_largo
#print axioms CodexBAvocetasCuantasClasesHayAUnaDistanciaFijaDelMaximo.frontera
