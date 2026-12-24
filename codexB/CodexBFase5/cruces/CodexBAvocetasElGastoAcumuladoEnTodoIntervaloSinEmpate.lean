import CodexBAvocetasUnTestFinitoParaCualquierListaDeFinalesPedidos

/- Codex B · R1783 · Avocetas. Tras las dos primeras fichas, cada paso sin empate cuesta una o dos más. -/
namespace CodexBAvocetasElGastoAcumuladoEnTodoIntervaloSinEmpate
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma inicial ultimo conjunto vuelve)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite Ras existe siguiente)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa domina_coste)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza mismo_resto decide_pesos)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le monotono)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasCuandoSeRepiteTodoElPrincipioDeLaPalabraMinima (subaditivo)
open CodexBAvocetasPonerElMismoPrincipioDelanteDeCadaPalabra (peso_final paridad restaura)
open CodexBAvocetasLaFormulaAfinParaElPrecioDeUnSufijo (junta_coste escala partida)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (avanza gasto total paso)
open CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores (desigual)
open CodexBAvocetasUnaListaCalculableParaCadaAlturaYCadaPresupuesto (hasta)
open CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto (En cima cumbre Admisible)
open CodexBAvocetasQueHayQueLeerDelPrincipioCuandoYaSeConoceElFinal (guiaLocal Precede coincide_final)
open CodexBAvocetasUnaSolaEscalaParaTodasLasPerdidasDelFinal (evaluacion)
open CodexBAvocetasUnaPreguntaFinitaSobreTodosLosPrincipios (Lectura)
open CodexBAvocetasUnCorteRacionalPorCadaPesoQueSeVaALeer (guia plantilla)
open CodexBAvocetasLaParticionDeUnIntervaloPorUnConjuntoFinito (entorno derecha extremos Grupo)
open CodexBAvocetasLosMismosCortesParaTodosLosFinales (borde)
open CodexBAvocetasTodaLaTablaDeRespuestasEsConstanteEntreCortes (Plano plano)
open CodexBAvocetasLasTablasDeTodosLosLargosSeLeenEnUnaListaFinita (Lista Finales)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)

theorem primera (i x y : ℕ) : total (i+1) x y=total i x y+gasto i x y := by
  rw [total,total,sum_range_succ]

theorem dos (e : peso r x<peso r y) : 2≤total r x y := by
  induction r with
  | zero => simp [peso] at e
  | succ r ih =>
    rw [primera,gasto,ite_eq_left e]
    split
    next q =>
      have p := partes r y
      have v := Nat.mod_lt (iterar r y) (by decide : 0<2)
      unfold avanza at q
      have h := ih (by omega)
      omega
    omega

theorem tramo (e : ∀j≤B,peso (r+j) x<peso (r+j) y) :
    total (r+B) x y+peso (r+B) x=total r x y+peso r x+2*B := by
  induction B with
  | zero => simp
  | succ B ih =>
    have p := ih fun _ l=>e _ (by omega)
    have t := e (B+1) le_rfl
    rw [←add_assoc] at t ⊢
    rw [primera,gasto,ite_eq_left t,paso (r+B) x]
    split <;> omega

theorem largo (u : Ras N x) (t : r+B≤N) (e : ∀j≤B,peso (r+j) x<peso (r+j) y) :
    2+2*B≤total N x y+minimo B := by
  have l := tramo e
  have g := subaditivo r B
  have a := dos (e 0 (Nat.zero_le B))
  rw [add_zero] at a
  have s := hasta t x y
  rw [u _ t,u _ (by omega)] at l
  omega

end CodexBAvocetasElGastoAcumuladoEnTodoIntervaloSinEmpate
#print axioms CodexBAvocetasElGastoAcumuladoEnTodoIntervaloSinEmpate.primera
#print axioms CodexBAvocetasElGastoAcumuladoEnTodoIntervaloSinEmpate.dos
#print axioms CodexBAvocetasElGastoAcumuladoEnTodoIntervaloSinEmpate.tramo
#print axioms CodexBAvocetasElGastoAcumuladoEnTodoIntervaloSinEmpate.largo
