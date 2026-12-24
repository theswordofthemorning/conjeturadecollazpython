import CodexBAvocetasUnMismoTopeDeEsperaParaTodosLosMapasDeFinales

/- Codex B · R1781 · Avocetas. Hasta los finales permitidos antes de la franja regular reaparecen con espera acotada. -/
namespace CodexBAvocetasTodosLosAciertosDelPrincipioReaparecenJuntos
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
open CodexBAvocetasElPesoNecesarioParaTerminarConParidadesDadas (necesita nivel suficiente minima entra cota admite)
open CodexBAvocetasElUnicoPerfilDePesosMasBajosConFinalDado (envolvente Ajusta faltan posible alcanza realiza_minimo mejor)
open CodexBAvocetasLaVisitaAnteriorPagaLaDiferenciaDeUnPeso (puede separa anterior uno_menos)
open CodexBAvocetasComoPaganLosUltimosDosInversosDelPrincipio (sube primero orden antes precio)
open CodexBAvocetasElMejorPrincipioParaCualquierFinal (cuenta terminal suma_igual optimo)
open CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto (cima cumbre coincide En Admisible cierra decide_final)
open CodexBAvocetasCuantoPrincipioSePuedeReemplazarPorLaGuia (basta viable limpio universal)
open CodexBAvocetasQueHayQueLeerDelPrincipioCuandoYaSeConoceElFinal (guiaLocal coincide_final corte Precede tras_guia)
open CodexBAvocetasUnaSolaEscalaParaTodasLasPerdidasDelFinal (tarifa desplaza aplica evaluacion)
open CodexBAvocetasUnaPreguntaFinitaSobreTodosLosPrincipios (Opcion Lectura traduce)
open CodexBAvocetasUnCorteRacionalPorCadaPesoQueSeVaALeer (umbral guia doble linea plantilla)
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo Dentro Ancho superior)
open CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza (techo)
open CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque (exacto)
open CodexBAvocetasLaParticionDeUnIntervaloPorUnConjuntoFinito (Grupo encadena extremos derecha izquierda entorno)
open CodexBAvocetasLosMismosCortesParaTodosLosFinales (cortes iguales previa_igual tarifa_igual borde)
open CodexBAvocetasTodaLaTablaDeRespuestasEsConstanteEntreCortes (Plano precio_igual plano lee_final)
open CodexBAvocetasLasTablasDeTodosLosLargosSeLeenEnUnaListaFinita (Lista Finales opciones calendario todas)
open CodexBAvocetasUnMismoTopeDeEsperaParaTodosLosMapasDeFinales (plazo_comun tabla_en repite)

open CodexBAvocetasElSiguientePasoQueCambiaLaFraccionInferior (hay_salto)
open CodexBAvocetasElMenorPlazoParaEncontrarElPrefijoCompleto (encuentra)
open CodexBAvocetasCuandoSeRepiteTodoElPrincipioDeLaPalabraMinima (Copia)
open CodexBAvocetasElCalendarioQueCopiaHastaElUltimoExceso (maxima)
open CodexBAvocetasLasCopiasReducenLaPerdidaDeTodaLaFamilia (total_copia)

theorem copia_temprana (t : Copia (i+d) k) (h : Admisible i d y ω) :
    Admisible (k+i) d y ω := by
  obtain ⟨x,_,w⟩ := existe k
  obtain ⟨z,_,e,p,b⟩ := h
  obtain ⟨q,_,v⟩ := hay (i+d)
  rw [cumbre v] at b
  obtain ⟨a,c⟩ := total_copia w t v p b
  refine ⟨junta k (i+d+1) x z,?_,(coincide_final rfl _ _ _).trans e,?_⟩
  · rw [add_assoc k i,add_assoc k (i+d)]
    exact (arma ..).1
  rw [add_assoc k i]
  exact ⟨a,by rw [cumbre ((maxima w v).mpr t)];exact c⟩

theorem incluye (l : 0<d) (i N : ℕ) (ω : ℚ) :
    ∃j,N≤j ∧ ∀y,Finales i d ω y → Finales j d ω y := by
  obtain ⟨a,r,b,s,t⟩ := hay_salto (by omega : 0< i+d)
  obtain ⟨k,p,_,c⟩ := encuentra t N
  exact ⟨k+i,by omega,fun _ v=>copia_temprana c v⟩

theorem todas_juntas (l : 0<d) (s : 0≤ω) :
    ∃H,∀i n,∃j,n≤j ∧ j<n+H ∧ ∀y,Finales i d ω y → Finales j d ω y := by
  obtain ⟨H,h⟩ := repite l s
  refine ⟨H,?_⟩
  intro i n
  obtain ⟨k,p,t⟩ := incluye l i (2*d) ω
  obtain ⟨j,u,v,e⟩ := h k p n
  exact ⟨j,u,v,by rw [←e];exact t⟩

end CodexBAvocetasTodosLosAciertosDelPrincipioReaparecenJuntos
#print axioms CodexBAvocetasTodosLosAciertosDelPrincipioReaparecenJuntos.copia_temprana
#print axioms CodexBAvocetasTodosLosAciertosDelPrincipioReaparecenJuntos.incluye
#print axioms CodexBAvocetasTodosLosAciertosDelPrincipioReaparecenJuntos.todas_juntas
