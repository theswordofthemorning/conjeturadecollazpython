import CodexBAvocetasLasTablasDeTodosLosLargosSeLeenEnUnaListaFinita

/- Codex B · R1780 · Avocetas. Hay un único plazo finito dentro del que se ven todos los mapas posibles, incluyendo sus ausencias. -/
namespace CodexBAvocetasUnMismoTopeDeEsperaParaTodosLosMapasDeFinales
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

theorem plazo_comun (b : 2^(B+d)≤3^B) (l : 0<d) (s : 0≤ω) :
    ∃H,∀θ∈Lista B d ω,∀n,∃r,n≤r ∧ r<n+H ∧ Finales (r+B) d ω=Plano B d ω θ := by
  classical
  choose h f using fun (θ : {θ // θ∈Lista B d ω})=>calendario b l s θ.property
  refine ⟨(Lista B d ω).attach.sup h,?_⟩
  intro θ t n
  obtain ⟨r,p,q,z⟩ := f ⟨θ,t⟩ n
  exact ⟨r,p,q.trans_le (Nat.add_le_add_left (le_sup (f:=h) (mem_attach _ ⟨θ,t⟩)) _),z⟩

theorem tabla_en (b : 2^(B+d)≤3^B) (l : 0<d) (s : 0≤ω) :
    ∃H,∀i,B≤ i → ∀n,∃j,n≤j ∧ j<n+H ∧ Finales i d ω=Finales j d ω := by
  obtain ⟨H,h⟩ := plazo_comun b l s
  refine ⟨B+H,?_⟩
  intro i u n
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le u
  obtain ⟨θ,t,e⟩ := opciones b l s k
  obtain ⟨r,p,q,f⟩ := h θ t n
  rw [add_comm B k]
  exact ⟨r+B,by omega,by omega,e.trans f.symm⟩

theorem repite (l : 0<d) (s : 0≤ω) :
    ∃H,∀i,2*d≤ i → ∀n,∃j,n≤j ∧ j<n+H ∧ Finales i d ω=Finales j d ω :=
  tabla_en (basta d) l s

end CodexBAvocetasUnMismoTopeDeEsperaParaTodosLosMapasDeFinales
#print axioms CodexBAvocetasUnMismoTopeDeEsperaParaTodosLosMapasDeFinales.plazo_comun
#print axioms CodexBAvocetasUnMismoTopeDeEsperaParaTodosLosMapasDeFinales.tabla_en
#print axioms CodexBAvocetasUnMismoTopeDeEsperaParaTodosLosMapasDeFinales.repite
