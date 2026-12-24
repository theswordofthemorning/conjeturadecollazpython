import CodexBAvocetasLaParticionDeUnIntervaloPorUnConjuntoFinito

/- Codex B · R1777 · Avocetas. Una única colección finita de fracciones funciona para todo el conjunto de finales. -/
namespace CodexBAvocetasLosMismosCortesParaTodosLosFinales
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

def cortes (L : ℕ) := (range (L+1)).image umbral

theorem iguales (h : Grupo (cortes L) θ η) (u : j≤L) : guia θ j=guia η j := by
  have v := h (umbral j) (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩)
  unfold guia
  split_ifs <;> first | rfl | tauto

theorem previa_igual (h : Grupo (cortes L) θ η) (v : ℕ) :
    Precede L (guia θ) v ↔ Precede L (guia η) v := by
  exact forall_congr' fun _=>forall_congr' fun l=>by rw [iguales h l]

theorem tarifa_igual (h : Grupo (cortes L) θ η) (v : ℕ) :
    tarifa L (guia θ) v=tarifa L (guia η) v := by
  have t : ∑j ∈ range L,factor j (guia θ j)=∑j ∈ range L,factor j (guia η j) :=
    sum_congr rfl fun j l=>by rw [iguales h (mem_range.mp l).le]
  rw [tarifa,tarifa,t,iguales h le_rfl]

def borde (L : ℕ) (ω : ℚ) := cortes L ∪ (extremos (cortes L)).biUnion
  fun β=>(range (2^(L+1))).image fun v=>ω/tarifa L (guia β) v

end CodexBAvocetasLosMismosCortesParaTodosLosFinales
#print axioms CodexBAvocetasLosMismosCortesParaTodosLosFinales.iguales
#print axioms CodexBAvocetasLosMismosCortesParaTodosLosFinales.previa_igual
#print axioms CodexBAvocetasLosMismosCortesParaTodosLosFinales.tarifa_igual
