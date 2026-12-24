import CodexBAvocetasLoQueCuestaUnaFichaEnUnidadesDelOrigen

/- Codex B · R1669 · Avocetas. Hasta dos pasos antes del final las fichas pagadas son a lo sumo dieciocho veces la pérdida total. Si se pagó alguna, la cota es estricta. -/
namespace CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores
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

theorem interna (h : Extrema (d+1) x) (v : Previa (d+2) y) :
    (∑i ∈ range d,diferencia (i+1) x y)≤4*(coste (d+2) x-coste (d+2) y) := by
  have a := desglose h y
  have e : (∑i ∈ range (d+1),diferencia i x y)=
      diferencia 0 x y+∑i ∈ range d,diferencia (i+1) x y := by
    rw [add_comm d 1,sum_range_add]
    simp only [sum_range_one,add_comm 1]
  rw [e] at a
  linarith only [a,positiva_dif h.1 v (Nat.zero_le _),positiva_dif h.1 v le_rfl,
    final_cualquiera (d+1) y]

theorem desigual (h : Extrema (d+1) x) (v : Previa (d+2) y)
    (t : 0<total d x y) :
    (total d x y:ℚ)<18*(coste (d+2) x-coste (d+2) y) := by
  have a : ∃i ∈ range d,peso (i+1) x<peso (i+1) y := by
    by_contra! e
    apply t.ne'
    apply sum_eq_zero
    intro i l
    exact ite_eq_right (not_lt.mpr (e i l))
  obtain ⟨i,l,u⟩ := a
  have b : 2*(total d x y:ℚ)<9*∑i ∈ range d,diferencia (i+1) x y := by
    rw [total,Nat.cast_sum,mul_sum,mul_sum]
    exact sum_lt_sum (fun j g=>vale h.1 v (Nat.lt_succ_of_lt (mem_range.mp g)))
      ⟨i,l,cobra h.1 (Nat.lt_succ_of_lt (mem_range.mp l)) u⟩
  linarith only [b,interna h v]

theorem gasta (h : Extrema (d+1) x) (v : Previa (d+2) y) :
    (total d x y:ℚ)≤18*(coste (d+2) x-coste (d+2) y) := by
  have b : 2*(total d x y:ℚ)≤9*∑i ∈ range d,diferencia (i+1) x y := by
    rw [total,Nat.cast_sum,mul_sum,mul_sum]
    exact sum_le_sum (fun j g=>vale h.1 v (Nat.lt_succ_of_lt (mem_range.mp g)))
  linarith only [b,interna h v]

theorem pierde (h : Extrema (d+1) x) (v : Previa (d+2) y) (u : K<total d x y) :
    (K:ℚ)+1<18*(coste (d+2) x-coste (d+2) y) := by
  have b : (K:ℚ)+1≤total d x y := by exact_mod_cast u
  exact b.trans_lt (desigual h v (Nat.zero_le K |>.trans_lt u))

end CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores
#print axioms CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores.interna
#print axioms CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores.desigual
#print axioms CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores.gasta
#print axioms CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores.pierde
