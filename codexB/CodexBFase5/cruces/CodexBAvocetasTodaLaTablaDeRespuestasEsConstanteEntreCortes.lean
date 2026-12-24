import CodexBAvocetasLosMismosCortesParaTodosLosFinales

/- Codex B · R1778 · Avocetas. Al cambiar de fase se conservan a la vez los finales posibles e imposibles. -/
namespace CodexBAvocetasTodaLaTablaDeRespuestasEsConstanteEntreCortes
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

def Plano (B d : ℕ) (ω θ : ℚ) (y : ℕ) := Lectura B d y (guia θ) θ ω

theorem precio_igual (l : 1/3<θ) (p : θ≤1) (q : 1/3<η)
    (s : 0≤ω) (h : Grupo (borde L ω) θ η) (e : v<2^(L+1)) :
    θ*tarifa L (guia θ) v≤ω ↔ η*tarifa L (guia η) v≤ω := by
  have t : Grupo (cortes L) θ η := fun u a=>h u (mem_union_left _ a)
  rw [←tarifa_igual t]
  by_cases a : 0<tarifa L (guia θ) v
  · rw [←le_div_iff₀ a,←le_div_iff₀ a]
    obtain ⟨β,b,_,g⟩ := derecha (cortes L) l p
    apply h
    exact mem_union_right _ (mem_biUnion.mpr ⟨β,b,mem_image.mpr
      ⟨v,mem_range.mpr e,by rw [tarifa_igual g]⟩⟩)
  have u := (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤θ) (le_of_not_gt a)).trans s
  have w := (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤η) (le_of_not_gt a)).trans s
  exact iff_of_true u w

theorem plano (l : 1/3<θ) (p : θ≤1) (q : 1/3<η)
    (s : 0≤ω) (h : Grupo (borde (B+d) ω) θ η) (y : ℕ) :
    Plano B d ω θ y ↔ Plano B d ω η y := by
  have t : Grupo (cortes (B+d)) θ η := fun u a=>h u (mem_union_left _ a)
  constructor
  · rintro ⟨v,⟨a,b,c⟩,e⟩
    exact ⟨v,⟨a,b,(previa_igual t _).mp c⟩,(precio_igual l p q s h a).mp e⟩
  rintro ⟨v,⟨a,b,c⟩,e⟩
  exact ⟨v,⟨a,b,(previa_igual t _).mpr c⟩,(precio_igual l p q s h a).mpr e⟩

theorem lee_final (b : 2^(B+d)≤3^B) (l : 0<d) (r y : ℕ) (ω : ℚ) :
    Admisible (r+B) d y ω ↔ Plano B d ω (fase r) y := by
  rw [traduce b l,plantilla]
  rfl

end CodexBAvocetasTodaLaTablaDeRespuestasEsConstanteEntreCortes
#print axioms CodexBAvocetasTodaLaTablaDeRespuestasEsConstanteEntreCortes.precio_igual
#print axioms CodexBAvocetasTodaLaTablaDeRespuestasEsConstanteEntreCortes.plano
#print axioms CodexBAvocetasTodaLaTablaDeRespuestasEsConstanteEntreCortes.lee_final
