import CodexBAvocetasLaDistanciaParaEncontrarUnEmpateSoloDependeDelPresupuesto

/- Codex B · R1785 · Avocetas. Al rehacer hasta el empate, se conservan los bits que le siguen y todos los costes posteriores mejoran en la misma cantidad. -/
namespace CodexBAvocetasSustituirTodoElPasadoHastaUnEmpate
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
open CodexBAvocetasElGastoAcumuladoEnTodoIntervaloSinEmpate (primera dos tramo largo)
open CodexBAvocetasLaDistanciaParaEncontrarUnEmpateSoloDependeDelPresupuesto (Ajustable encuentro fijo ajustable)

noncomputable def cambia (p H x y : ℕ) := junta p H x (iterar p y)

theorem conserva (w : Ras p x) (u : peso p y=minimo p) (e : p≤j) (t : j≤p+H) :
    peso j (cambia p H x y)=peso j y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [cambia,peso_final (by omega),w _ le_rfl,suma,u]

theorem mejorado (w : Ras p x) (u : peso p y=minimo p)
    (v : Previa (p+1) y) (H : ℕ) : coste p y≤coste p (cambia p H x y) := by
  have a := CodexBAvocetasPonerElMismoPrincipioDelanteDeCadaPalabra.primera w H (iterar p y)
  have t : ∑j ∈ range p,inversa j y≤∑j ∈ range p,inversa j (cambia p H x y) :=
    sum_le_sum fun _ l=>CodexBAvocetasElUltimoPasoQueHaceMayorElSumando.domina a v (mem_range.mp l).le
  have e := CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.suma p (cambia p H x y)
  rw [show inversa p (cambia p H x y)=inversa p y by
    rw [inversa,inversa,conserva w u le_rfl (by omega)]] at e
  linarith only [e,t,CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.suma p y]

theorem anterior (w : Ras p x) (u : peso p y=minimo p) (e : p≤j) (t : j≤p+H) :
    coste j (cambia p H x y)-coste j y=coste p (cambia p H x y)-coste p y := by
  induction j, e using Nat.le_induction with
  | base => rfl
  | succ j l ih =>
    have a := CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.paso j (cambia p H x y)
    have eq (i : ℕ) (r : p≤ i) (s : i≤p+H) :
        inversa i (cambia p H x y)=inversa i y := by
      rw [inversa,inversa,conserva w u r s]
    rw [eq j l (by omega),eq _ (by omega) t] at a
    linarith only [a,CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.paso j y,ih (by omega)]

end CodexBAvocetasSustituirTodoElPasadoHastaUnEmpate
#print axioms CodexBAvocetasSustituirTodoElPasadoHastaUnEmpate.conserva
#print axioms CodexBAvocetasSustituirTodoElPasadoHastaUnEmpate.mejorado
#print axioms CodexBAvocetasSustituirTodoElPasadoHastaUnEmpate.anterior
