import CodexBAvocetasTodosLosAciertosDelPrincipioReaparecenJuntos

/- Codex B · R1782 · Avocetas. Se permite exigir todos los finales a la vez o estudiar condiciones que incluyan ausencias. -/
namespace CodexBAvocetasUnTestFinitoParaCualquierListaDeFinalesPedidos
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
open CodexBAvocetasTodosLosAciertosDelPrincipioReaparecenJuntos (copia_temprana incluye todas_juntas)

theorem cualquiera (b : 2^(B+d)≤3^B) (l : 0<d) (s : 0≤ω)
    (P : (ℕ → Prop) → Prop) :
    (∃i,P (Finales i d ω)) ↔
      (∃i<B,P (Finales i d ω)) ∨ ∃θ∈Lista B d ω,P (Plano B d ω θ) := by
  rw [←todas b l s P]
  constructor
  · rintro ⟨i,t⟩
    rcases lt_or_ge i B with h|h
    · exact Or.inl ⟨i,h,t⟩
    exact Or.inr ⟨i-B,by rwa [Nat.sub_add_cancel h]⟩
  rintro (⟨i,_,t⟩|⟨r,t⟩)
  · exact ⟨i,t⟩
  exact ⟨r+B,t⟩

theorem siempre (b : 2^(B+d)≤3^B) (l : 0<d) (s : 0≤ω)
    (P : (ℕ → Prop) → Prop) :
    (∀i,P (Finales i d ω)) ↔
      (∀i<B,P (Finales i d ω)) ∧ ∀θ∈Lista B d ω,P (Plano B d ω θ) := by
  simpa only [not_exists,not_or,not_and,not_not] using
    not_congr (cualquiera b l s (fun A=>¬P A))

theorem parcial (b : 2^(B+d)≤3^B) (l : 0<d) (s : 0≤ω) (A : Finset ℕ) :
    (∃i,∀y∈A,Admisible i d y ω) ↔ ∃θ∈Lista B d ω,∀y∈A,Plano B d ω θ y := by
  rw [←todas b l s (fun T=>∀y∈A,T y)]
  constructor
  · rintro ⟨i,t⟩
    obtain ⟨j,g,e⟩ := incluye l i B ω
    refine ⟨j-B,?_⟩
    rw [Nat.sub_add_cancel g]
    exact fun y p=>e y (t y p)
  exact fun ⟨r,t⟩=>⟨r+B,t⟩

end CodexBAvocetasUnTestFinitoParaCualquierListaDeFinalesPedidos
#print axioms CodexBAvocetasUnTestFinitoParaCualquierListaDeFinalesPedidos.cualquiera
#print axioms CodexBAvocetasUnTestFinitoParaCualquierListaDeFinalesPedidos.siempre
#print axioms CodexBAvocetasUnTestFinitoParaCualquierListaDeFinalesPedidos.parcial
