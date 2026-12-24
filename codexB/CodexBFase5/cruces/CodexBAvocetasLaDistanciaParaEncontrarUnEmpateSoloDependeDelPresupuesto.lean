import CodexBAvocetasElGastoAcumuladoEnTodoIntervaloSinEmpate

/- Codex B · R1784 · Avocetas. Todo intervalo interior suficientemente largo tiene una coincidencia de peso con la guía. -/
namespace CodexBAvocetasLaDistanciaParaEncontrarUnEmpateSoloDependeDelPresupuesto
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

def Ajustable (B : ℕ) (ω : ℚ) := 18*ω+minimo B≤2+2*(B:ℚ)

theorem encuentro (c : Ajustable B ω) (e : En (N+1) ω y) (g : r+B≤N) :
    ∃p,r≤p ∧ p≤r+B ∧ peso p y=minimo p := by
  obtain ⟨x,_,h⟩ := hay (N+1)
  have v : Previa (N+2) y := e.1
  by_contra! z
  have b (j : ℕ) (q : j≤B) : peso (r+j) x<peso (r+j) y := by
    rw [h.1 _ (by omega)]
    exact lt_of_le_of_ne (limite v (by omega)) (z _ (by omega) (by omega)).symm
  have w := largo (show Ras N x from fun _ l=>h.1 _ (by omega)) g b
  have t : minimo B≤B := minimo_le.mpr (Nat.pow_le_pow_left (by decide) _)
  have p := desigual h v (by omega)
  have f := e.2
  rw [cumbre h] at f
  have a : 2+2*(B:ℚ)≤total N x y+(minimo B:ℚ) := by exact_mod_cast w
  unfold Ajustable at c
  linarith only [a,c,p,f]

theorem fijo (s : 18*ω≤(B:ℚ)+2) : Ajustable B ω := by
  have t : (minimo B:ℚ)≤B := by
    exact_mod_cast (show minimo B≤B from minimo_le.mpr (Nat.pow_le_pow_left (by decide) _))
  unfold Ajustable
  linarith only [s,t]

theorem ajustable (ω : ℚ) : ∃B,Ajustable B ω := by
  obtain ⟨B,h⟩ := exists_nat_gt (18*ω)
  exact ⟨B,fijo (by linarith)⟩

end CodexBAvocetasLaDistanciaParaEncontrarUnEmpateSoloDependeDelPresupuesto
#print axioms CodexBAvocetasLaDistanciaParaEncontrarUnEmpateSoloDependeDelPresupuesto.encuentro
#print axioms CodexBAvocetasLaDistanciaParaEncontrarUnEmpateSoloDependeDelPresupuesto.fijo
#print axioms CodexBAvocetasLaDistanciaParaEncontrarUnEmpateSoloDependeDelPresupuesto.ajustable
