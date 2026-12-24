import CodexBAvocetasLosTresPreciosDelUltimoPaso

/- Codex B · R1795 · Avocetas. Tras una pausa la guía avanza y el tercer paso decide de qué lado de tres octavos se partió. -/
namespace CodexBAvocetasLaFaseDeLasTresPosicionesSiguientes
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
open CodexBAvocetasLosTresPreciosDelUltimoPaso (cero igual estaciona precio_uno precio_dos grande)

theorem pausa (j : ℕ) : Pausa j ↔ fase j≤1/2 := by
  constructor
  · intro u
    have t := piso (j+1)
    rw [u,pow_succ] at t
    rw [fase,factor,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact_mod_cast t
  exact CodexBAvocetasEnCadaPosicionDeFaseBajaSePuedeHacerUnCambio.pausa_corta

theorem doble (u : Pausa j) : fase (j+1)=2*fase j := by
  rw [fase,factor,u,fase,factor,pow_succ]
  ring

theorem paso (u : ¬Pausa j) : fase (j+1)=2*fase j/3 := by
  rw [fase,factor,uno u,fase,factor,pow_succ,pow_succ]
  ring

theorem siempre (u : Pausa j) : fase (j+2)=4*fase j/3 := by
  rw [paso (no_juntas u),doble u]
  ring

theorem estrecha (u : Pausa j) : Pausa (j+2) ↔ fase j≤3/8 := by
  rw [pausa,siempre u]
  constructor <;> intro h <;> linarith

theorem tercero (u : Pausa j) (z : Pausa (j+2)) : fase (j+3)=8*fase j/3 := by
  rw [doble z,siempre u]
  ring

end CodexBAvocetasLaFaseDeLasTresPosicionesSiguientes
#print axioms CodexBAvocetasLaFaseDeLasTresPosicionesSiguientes.pausa
#print axioms CodexBAvocetasLaFaseDeLasTresPosicionesSiguientes.doble
#print axioms CodexBAvocetasLaFaseDeLasTresPosicionesSiguientes.paso
#print axioms CodexBAvocetasLaFaseDeLasTresPosicionesSiguientes.siempre
#print axioms CodexBAvocetasLaFaseDeLasTresPosicionesSiguientes.estrecha
#print axioms CodexBAvocetasLaFaseDeLasTresPosicionesSiguientes.tercero
