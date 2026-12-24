import CodexBAvocetasMedirUnaPerdidaPorElInteriorYPorElUltimoPaso

/- Codex B · R1794 · Avocetas. El último peso y la última paridad determinan la parte final del gasto. -/
namespace CodexBAvocetasLosTresPreciosDelUltimoPaso
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma inicial ultimo conjunto vuelve)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite Ras existe siguiente)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa domina_coste)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa)
open CodexBAvocetasElRitmoDeLasSegundasClases (uno separadas no_juntas)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza mismo_resto decide_pesos)
open CodexBAvocetasElPrimerDesvioCuestaMasQueLosSiguientes (empieza desglose)
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (avanza gasto total)
open CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores (pierde)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le monotono)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasUnaListaCalculableParaCadaAlturaYCadaPresupuesto (hasta)
open CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto (En cima cumbre Admisible)
open CodexBAvocetasElGastoAcumuladoEnTodoIntervaloSinEmpate (primera dos)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasMedirUnaPerdidaPorElInteriorYPorElUltimoPaso (franja falta punta precio saldo admite)

theorem cero (u : peso j y=minimo j) : falta j y=0 := by
  rw [falta,inversa,u,fase,factor,sub_self]

theorem igual (u : peso j y=minimo j) :
    punta j y=if iterar j y%2=0 then 12*fase j else 0 := by
  rw [punta,cero u,show inversa j y=fase j by rw [inversa,u];rfl]
  split <;> ring

theorem estaciona (u : peso j y=minimo j+1) : inversa j y=fase j/3 := by
  rw [inversa,u,fase,factor,pow_succ]
  ring

theorem precio_uno (u : peso j y=minimo j+1) : falta j y=2*fase j/3 := by
  rw [falta,estaciona u]
  ring

theorem precio_dos (u : peso j y=minimo j+1) :
    punta j y=if iterar j y%2=0 then 6*fase j else 2*fase j := by
  rw [punta,precio_uno u,estaciona u]
  split <;> ring

theorem grande (u : minimo j<peso j y) : 2*fase j≤punta j y := by
  have p := positiva j y
  rw [punta,falta]
  split
  · linarith only [p,(rango j).1]
  have a : inversa j y≤fase j/3 := by
    rw [inversa,fase,factor,show (2:ℚ)^j/3^minimo j/3=2^j/3^(minimo j+1) by rw [pow_succ];ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) u)
  linarith only [a]

end CodexBAvocetasLosTresPreciosDelUltimoPaso
#print axioms CodexBAvocetasLosTresPreciosDelUltimoPaso.cero
#print axioms CodexBAvocetasLosTresPreciosDelUltimoPaso.igual
#print axioms CodexBAvocetasLosTresPreciosDelUltimoPaso.estaciona
#print axioms CodexBAvocetasLosTresPreciosDelUltimoPaso.precio_uno
#print axioms CodexBAvocetasLosTresPreciosDelUltimoPaso.precio_dos
#print axioms CodexBAvocetasLosTresPreciosDelUltimoPaso.grande
