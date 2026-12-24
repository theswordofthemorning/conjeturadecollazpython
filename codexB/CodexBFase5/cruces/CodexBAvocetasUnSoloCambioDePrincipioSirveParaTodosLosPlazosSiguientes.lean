import CodexBAvocetasSustituirTodoElPasadoHastaUnEmpate

/- Codex B · R1786 · Avocetas. Se pueden preservar a la vez las condiciones de todos los finales a partir del corte. -/
namespace CodexBAvocetasUnSoloCambioDePrincipioSirveParaTodosLosPlazosSiguientes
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
open CodexBAvocetasSustituirTodoElPasadoHastaUnEmpate (cambia conserva mejorado anterior)

theorem cola (w : Ras p x) (u : peso p y=minimo p) (e : p≤j) (t : j+h≤p+H) :
    iterar j (cambia p H x y)≡iterar j y [MOD 2^h] := by
  apply mismo_resto
  intro k l
  have a := conserva w u (by omega : p≤j+k) (by omega : j+k≤p+H)
  rw [suma,suma,conserva w u e (by omega)] at a
  omega

theorem permanece (w : Ras p x) (u : peso p y=minimo p)
    (e : p≤j) (t : j+1≤p+H) (v : En j ω y) : En j ω (cambia p H x y) := by
  refine ⟨?_,?_⟩
  · intro i l
    rcases le_or_gt i p with a|a
    · rw [cambia,inicial a,w _ a]
      exact piso i
    rw [conserva w u a.le (by omega)]
    exact v.1 _ l
  have p1 := anterior w u (by omega : p≤j+1) t
  have p2 := mejorado w u (fun i l=>v.1 i (by omega)) H
  linarith only [p1,p2,v.2]

theorem asegura (c : Ajustable B ω) (e : En (N+1) ω y) (g : r+B≤N) (t : N+2≤H) :
    ∃z<2^H,Ras r z ∧
      (∀j h,r+B≤j → j+h≤H → iterar j z≡iterar j y [MOD 2^h]) ∧
      (∀j β,r+B≤j → j+1≤H → En j β y → En j β z) := by
  obtain ⟨p,l,a,u⟩ := encuentro c e g
  obtain ⟨x,_,w⟩ := existe p
  refine ⟨cambia p (H-p) x y,?_,?_,?_,?_⟩
  · exact (arma ..).1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · intro j q
    rw [cambia,inicial (by omega)]
    exact w _ (by omega)
  · exact fun _ _ _ _=>cola w u (by omega) (by omega)
  exact fun _ _ _ _=>permanece w u (by omega) (by omega)

end CodexBAvocetasUnSoloCambioDePrincipioSirveParaTodosLosPlazosSiguientes
#print axioms CodexBAvocetasUnSoloCambioDePrincipioSirveParaTodosLosPlazosSiguientes.cola
#print axioms CodexBAvocetasUnSoloCambioDePrincipioSirveParaTodosLosPlazosSiguientes.permanece
#print axioms CodexBAvocetasUnSoloCambioDePrincipioSirveParaTodosLosPlazosSiguientes.asegura
